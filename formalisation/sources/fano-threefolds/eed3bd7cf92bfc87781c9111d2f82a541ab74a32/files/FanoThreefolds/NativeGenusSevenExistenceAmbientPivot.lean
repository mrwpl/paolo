import FanoThreefolds.NativeGenusSevenExistenceCartanChartIdeal
import FanoThreefolds.NativeGenusSevenExistenceCoefficients
import FanoThreefolds.NativeGenusSevenExistenceRingEquations
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

abbrev pivotOpen (R : Type u) [CommRing R] (t : Fin 16) :
    (AlgebraicGeometry.Proj (polyGrading R 15)).affineOpens :=
  ⟨Proj.basicOpen (polyGrading R 15) (X t), isAffineOpen_basicOpen_X (R := R) t⟩

theorem formIdeal_pivot (R : Type u) [CommRing R] {d : ℕ} (a : polyGrading R 15 d) (t : Fin 16) :
    (ringFormIdeal R d a).ideal (pivotOpen R t) = Ideal.span {sectionsChartEquiv R t (dehomCoeff R t a.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (ringFormIdeal R d a), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme R a _ (Scheme.IdealSheafData.ker_subschemeι _) t

theorem forms_pivot (R : Type u) [CommRing R] {ι : Type*} (d : ι → ℕ)
    (a : ∀ i, polyGrading R 15 (d i)) (t : Fin 16) :
    (⨆ i, ringFormIdeal R (d i) (a i)).ideal (pivotOpen R t) =
      (Ideal.span (Set.range fun i => dehomCoeff R t (a i).val)).map (sectionsChartEquiv R t).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup, Ideal.map_iSup]
  exact iSup_congr (fun i => by rw [Ideal.map_span, Set.image_singleton, formIdeal_pivot] <;> rfl)

theorem dehom_map {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (t : Fin 16) (p : MvPolynomial (Fin 16) R) :
    MvPolynomial.map h (dehomCoeff R t p) = dehomCoeff S t (MvPolynomial.map h p) := by
  have eqn : (MvPolynomial.map h).comp (dehomCoeff R t) = (dehomCoeff S t).comp (MvPolynomial.map h) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [dehomCoeff_eq_aeval]
    · intro j; cases e : finSuccEquiv' t j <;> simp [dehomCoeff_eq_aeval, e]
  exact RingHom.congr_fun eqn p


theorem relativeAmbient_pivot (k : Type u) [Field k] (t : Fin 16) :
    (spinorOver (C : k →+* Coeff k)).ideal (pivotOpen (Coeff k) t) =
      ((ambientChartIdeal k t).map (MvPolynomial.map C)).map (sectionsChartEquiv (Coeff k) t).toRingHom := by
  let f := MvPolynomial.map (σ := Fin 15) (C : k →+* Coeff k)
  have span : (ambientChartIdeal k t).map f =
      Ideal.span (Set.range (fun i : Fin 10 => dehomCoeff (Coeff k) t
        (mapSpinorForm (C : k →+* Coeff k) (cartanQuadrics k i)).val)) := by
    rw [ambientChartIdeal, Ideal.map_span, ← Set.range_comp]
    apply congrArg Ideal.span
    apply congrArg Set.range
    exact funext (fun i : Fin 10 => dehom_map (C : k →+* Coeff k) t (cartanQuadrics k i).val)
  exact (forms_pivot (Coeff k) (fun _ : Fin 10 => 2)
    (fun i => mapSpinorForm (C : k →+* Coeff k) (cartanQuadrics k i)) t).trans
      (congrArg (Ideal.map (sectionsChartEquiv (Coeff k) t).toRingHom) span.symm)

end
end FanoThreefolds.PanelE.GenusSeven.Existence
