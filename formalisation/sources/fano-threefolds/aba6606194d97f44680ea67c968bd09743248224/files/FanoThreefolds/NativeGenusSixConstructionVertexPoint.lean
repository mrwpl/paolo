import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart
import StacksFrontier.AlgebraicGeometry.Scheme.SpecStalkHeight
import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension

open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (sectionsChartEquiv isAffineOpen_basicOpen_X)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Vertex

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

noncomputable abbrev ambient := AlgebraicGeometry.Proj (polyGrading k 10)

noncomputable def chart : (ambient k).affineOpens :=
  ⟨Proj.basicOpen (polyGrading k 10) (X (0 : Fin 11)),
    isAffineOpen_basicOpen_X (R := k) (0 : Fin 11)⟩

noncomputable abbrev affineEquiv : MvPolynomial (Fin 10) k ≃+* Γ(ambient k, (chart k).1) :=
  sectionsChartEquiv k (0 : Fin 11)

/-- The affine origin, given by evaluation of all ten variables at zero. -/
noncomputable def origin : PrimeSpectrum (MvPolynomial (Fin 10) k) :=
  ⟨RingHom.ker (constantCoeff : MvPolynomial (Fin 10) k →+* k),
    RingHom.ker_isPrime _⟩

private theorem origin_maximal : (origin k).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (constantCoeff : MvPolynomial (Fin 10) k →+* k)
    (fun a => ⟨C a, constantCoeff_C (Fin 10) a⟩)

/-- The standard ten-dimensional affine chart where the vertex coordinate is one. -/
noncomputable def inclusion : Spec (.of (MvPolynomial (Fin 10) k)) ⟶ ambient k :=
  Spec.map (affineEquiv k).toCommRingCatIso.inv ≫ (chart k).2.fromSpec

instance inclusion_open : IsOpenImmersion (inclusion k) := by
  letI : IsOpenImmersion (chart k).2.fromSpec := (chart k).2.isOpenImmersion_fromSpec
  unfold inclusion
  infer_instance

noncomputable def point : ambient k := inclusion k (origin k)

/-- The distinguished point is induced by the coefficient field itself. -/
noncomputable def rationalPoint : Spec (.of k) ⟶ ambient k :=
  Spec.map (CommRingCat.ofHom (constantCoeff : MvPolynomial (Fin 10) k →+* k)) ≫ inclusion k

theorem rationalPoint_closedPoint : rationalPoint k (closedPoint k) = point k := by
  apply congrArg (inclusion k)
  apply PrimeSpectrum.ext
  change (maximalIdeal k).comap (constantCoeff : MvPolynomial (Fin 10) k →+* k) =
    RingHom.ker (constantCoeff : MvPolynomial (Fin 10) k →+* k)
  rw [maximalIdeal_eq_bot]
  rfl

theorem point_mem_chart : point k ∈ (chart k).1 := by
  have memRange : point k ∈ Set.range (chart k).2.fromSpec :=
    ⟨Spec.map (affineEquiv k).toCommRingCatIso.inv (origin k), rfl⟩
  exact (Set.ext_iff.mp (chart k).2.range_fromSpec (point k)).mp memRange

theorem point_stalk_dimension : ringKrullDim ((ambient k).presheaf.stalk (point k)) = 10 := by
  let R : CommRingCat.{u} := .of (MvPolynomial (Fin 10) k)
  let x : Spec R := origin k
  let f : Spec R ⟶ ambient k := inclusion k
  letI : IsIso (f.stalkMap x) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := f)).mp (inclusion_open k)).2 x
  letI : (origin k).asIdeal.IsMaximal := origin_maximal k
  have height : (origin k).asIdeal.height = (10 : ℕ∞) :=
    (Stacks.MvPolynomial.height_eq_natCard_of_isMaximal k (Fin 10) (origin k).asIdeal).trans
      (by norm_num)
  calc
    _ = ringKrullDim ((Spec R).presheaf.stalk x) :=
      (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.ringKrullDim
    _ = ((origin k).asIdeal.height : WithBot ℕ∞) := ringKrullDim_stalk_spec R x
    _ = 10 := (congrArg (fun h : ℕ∞ => (h : WithBot ℕ∞)) height).trans (by norm_num)

/-- Normalize a polynomial in the ten direction coordinates and take its germ at
the specified projective point. -/
noncomputable def polynomialGerm :
    MvPolynomial (Fin 10) k →+* (ambient k).presheaf.stalk (point k) :=
  ((ambient k).presheaf.germ (chart k).1 (point k) (point_mem_chart k)).hom.comp
    (affineEquiv k).toRingHom

theorem variable_germ_mem (i : Fin 10) :
    polynomialGerm k (X i) ∈ maximalIdeal ((ambient k).presheaf.stalk (point k)) := by
  let U := chart k
  let v : ambient k := point k
  let g := ((ambient k).presheaf.germ U.1 v (point_mem_chart k)).hom
  let e := affineEquiv k
  letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have chartPrime : U.2.primeIdealOf ⟨v, point_mem_chart k⟩ =
      Spec.map e.toCommRingCatIso.inv (origin k) := by
    let p : Spec Γ(ambient k, U.1) := Spec.map e.toCommRingCatIso.inv (origin k)
    have value : U.2.fromSpec p = v := rfl
    exact U.2.fromSpec.isOpenEmbedding.injective
      ((U.2.fromSpec_primeIdealOf ⟨v, point_mem_chart k⟩).trans value.symm)
  have pull : (maximalIdeal ((ambient k).presheaf.stalk v)).comap g =
      (origin k).asIdeal.comap e.symm.toRingHom :=
    congrArg PrimeSpectrum.asIdeal
      ((U.2.primeIdealOf_eq_map_closedPoint ⟨v, point_mem_chart k⟩).symm.trans chartPrime)
  change e (X i) ∈ (maximalIdeal ((ambient k).presheaf.stalk v)).comap g
  rw [pull]
  change e.symm (e (X i)) ∈ RingHom.ker (constantCoeff : MvPolynomial (Fin 10) k →+* k)
  rw [RingEquiv.symm_apply_apply]
  exact RingHom.mem_ker.mpr (constantCoeff_X k i)

end FanoThreefolds.PanelE.GenusSix.Vertex
