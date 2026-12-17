import FanoThreefolds.NativeGenusSixConstructionSpecialDirectionChart

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
variable (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
variable (hc : Square.vertexScalar F ≠ 0) (i : Fin 7)

noncomputable def branchValue : sectionRing G i :=
  chartPresentation (closedQuadrics G).subschemeι i (dehomCoeff k i (Square.branchForm F).val)

noncomputable def vertexRatio : sectionRing (fullForms G F) i.succ :=
  chartPresentation (closedQuadrics (fullForms G F)).subschemeι i.succ
    (dehomCoeff k i.succ (X 0 + rename Fin.succ (Square.translationForm F).val))

noncomputable abbrev chartPolynomial : Polynomial (sectionRing G i) :=
  Polynomial.X ^ 2 - Polynomial.C (branchValue G F i)

private theorem equation_over_chart :
    (Square.directionEquation (chartIdeal G i) (dehomCoeff k i (Square.branchForm F).val)).map
      (chartCoordinateEquiv G i).symm.toRingHom = chartPolynomial G F i := by
  have branch : (chartCoordinateEquiv G i).symm
      (Ideal.Quotient.mk (chartIdeal G i) (dehomCoeff k i (Square.branchForm F).val)) =
      branchValue G F i := (chartCoordinateEquiv G i).symm_apply_eq.mpr
    (chartCoordinateEquiv_apply G i (dehomCoeff k i (Square.branchForm F).val)).symm
  rw [Square.directionEquation_eq, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  exact congrArg (fun t : sectionRing G i => Polynomial.X ^ 2 - Polynomial.C t) branch

private theorem associated_map_of_eq {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (p : Polynomial A) (q : Polynomial B) (h : p.map e.toRingHom = q) :
    Associated (p.map (e : A →+* B)) q := by
  have hom : (e : A →+* B) = e.toRingHom := RingHom.ext fun _ => rfl
  have eq := (congrArg (fun f : A →+* B => p.map f) hom).trans h
  exact (congrArg (fun z : Polynomial B => Associated z q) eq).mpr (Associated.refl q)

private noncomputable def changeBase :
    AdjoinRoot (Square.directionEquation (chartIdeal G i) (dehomCoeff k i (Square.branchForm F).val)) ≃+*
      AdjoinRoot (chartPolynomial G F i) :=
  AdjoinRoot.mapRingEquiv (chartCoordinateEquiv G i).symm _ _
    (associated_map_of_eq (chartCoordinateEquiv G i).symm _ _ (equation_over_chart G F i))

private theorem changeBase_coeff (r : sectionRing G i) :
    changeBase G F i (AdjoinRoot.of _ (chartCoordinateEquiv G i r)) =
      AdjoinRoot.of (chartPolynomial G F i) r := by
  rw [changeBase, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  exact congrArg (AdjoinRoot.of (chartPolynomial G F i)) ((chartCoordinateEquiv G i).symm_apply_apply r)

private theorem changeBase_root :
    changeBase G F i (AdjoinRoot.root _) = AdjoinRoot.root (chartPolynomial G F i) := by
  rw [changeBase, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]

private theorem chartRoot_scalar (r : sectionRing G i) :
    chartRoot G F hc i (baseChartMap G F hc i r) = AdjoinRoot.of _ (chartCoordinateEquiv G i r) :=
  (chartRoot G F hc i).apply_symm_apply _

/-- The actual affine chart of the section, as an algebra over the section ring
of the corresponding affine chart of the Plücker slice. -/
noncomputable def chartQuadraticAlgebra :
    letI := (baseChartMap G F hc i).toAlgebra
    sectionRing (fullForms G F) i.succ ≃ₐ[sectionRing G i] AdjoinRoot (chartPolynomial G F i) := by
  letI := (baseChartMap G F hc i).toAlgebra
  exact AlgEquiv.ofRingEquiv (f := (chartRoot G F hc i).trans (changeBase G F i))
    (fun r => (congrArg (changeBase G F i) (chartRoot_scalar G F hc i r)).trans
      (changeBase_coeff G F i r))

theorem chartQuadraticAlgebra_vertex :
    chartQuadraticAlgebra G F hc i (vertexRatio G F i) = AdjoinRoot.root (chartPolynomial G F i) :=
  (congrArg (changeBase G F i) (chartRoot_translated_vertex G F hc i)).trans (changeBase_root G F i)

private theorem rootBasis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (q : R) (e : S ≃ₐ[R] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C q)) (x : S)
    (hx : e x = AdjoinRoot.root _) :
    ∃ b : Module.Basis (Fin 2) R S, b 0 = 1 ∧ b 1 = x := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · letI : Subsingleton R := hR
    letI : Subsingleton S := Module.subsingleton R S
    exact ⟨.ofRepr (Module.subsingletonEquiv R S (Fin 2)), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · letI : Nontrivial R := hR
    let p : Polynomial R := Polynomial.X ^ 2 - Polynomial.C q
    let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C q (by decide : 2 ≠ 0))
    have dim : pb.dim = 2 := Polynomial.natDegree_X_pow_sub_C
    let b := (pb.basis.reindex (finCongr dim)).map e.symm.toLinearEquiv
    refine ⟨b, ?_, ?_⟩
    · change e.symm ((pb.basis.reindex (finCongr dim)) 0) = 1
      have zeroIndex : ((finCongr dim).symm (0 : Fin 2)).val = 0 := rfl
      rw [Module.Basis.reindex_apply, pb.basis_eq_pow, zeroIndex, pow_zero, map_one]
    · change e.symm ((pb.basis.reindex (finCongr dim)) 1) = x
      have h : (pb.basis.reindex (finCongr dim)) 1 = AdjoinRoot.root p := by
        rw [Module.Basis.reindex_apply, pb.basis_eq_pow]
        exact pow_one _
      exact (congrArg e.symm h).trans (e.symm_apply_eq.mpr hx.symm)

/-- The sections 1 and (X₀+h)/Xᵢ freely generate the actual chart algebra over its base. -/
theorem chartBasis :
    letI := (baseChartMap G F hc i).toAlgebra
    ∃ b : Module.Basis (Fin 2) (sectionRing G i) (sectionRing (fullForms G F) i.succ),
      b 0 = 1 ∧ b 1 = vertexRatio G F i := by
  letI := (baseChartMap G F hc i).toAlgebra
  exact rootBasis (branchValue G F i) (chartQuadraticAlgebra G F hc i) (vertexRatio G F i)
    (chartQuadraticAlgebra_vertex G F hc i)

end FanoThreefolds.PanelE.GenusSix.DirectionChart
