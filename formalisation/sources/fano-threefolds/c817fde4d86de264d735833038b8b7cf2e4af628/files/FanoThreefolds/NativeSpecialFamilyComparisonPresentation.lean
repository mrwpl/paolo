import FanoThreefolds.NativeSpecialFamilyComparisonIncidence
import FanoThreefolds.NativeGenusNineConstructionPresentation
import FanoThreefolds.NativeGenusSevenExistenceQuotientKernel
import FanoThreefolds.NativeGenusSixExistenceConeChart
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.GenusSix.Existence

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

def four : Fin 4 ≃ (Fin 3 ⊕ Unit) := (Fintype.equivFinOfCardEq (by decide)).symm

variable {R : Type u} [CommRing R]

def cut (H : NineForms R) (b : Fin 10) (i : Fin 4) : MvPolynomial (Fin 10) R :=
  dehomCoeff R b.succ (H (.inr (four i))).val

def coneRelations (H : NineForms R) (b : Fin 10) : Ideal (MvPolynomial (Fin 10) R) :=
  Ideal.span (Set.range fun i : Fin 5 => dehomCoeff R b.succ (H (.inl i)).val)

private theorem separate (H : NineForms R) (b : Fin 10) :
    Ideal.span (Set.range fun i => dehomCoeff R b.succ (H i).val) =
      coneRelations H b ⊔ Ideal.span (Set.range (cut H b)) := by
  rw [coneRelations,Ideal.span_range_eq_iSup,iSup_sum,Ideal.span_range_eq_iSup,
    Ideal.span_range_eq_iSup]
  exact congrArg (fun I => (⨆ i : Fin 5, Ideal.span {dehomCoeff R b.succ (H (.inl i)).val}) ⊔ I)
    (four.surjective.iSup_comp (fun i => Ideal.span {dehomCoeff R b.succ (H (.inr i)).val})).symm

variable {Y : Scheme.{u}} (j : Y ⟶ Ambient R) [IsClosedImmersion j] (H : NineForms R)
    (image : j.ker = incidence H) (b : Fin 10)

include image in
theorem chart_kernel :
    RingHom.ker (chartPresentation j b.succ) = coneRelations H b ⊔ Ideal.span (Set.range (cut H b)) := by
  let U : (Ambient R).affineOpens :=
    ⟨Proj.basicOpen (polyGrading R 10) (X b.succ),isAffineOpen_basicOpen_X (R := R) b.succ⟩
  let e := sectionsChartEquiv R b.succ
  let J := Ideal.span (Set.range fun i => dehomCoeff R b.succ (H i).val)
  have row (i : Nine) : (equation (H i)).ideal U =
      Ideal.span {e (dehomCoeff R b.succ (H i).val)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (equation (H i)),Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme R (H i) _ (Scheme.IdealSheafData.ker_subschemeι _) _
  have ker : RingHom.ker (j.app U.1).hom = J.map e.toRingHom := by
    rw [← Scheme.Hom.ker_apply,image]
    dsimp only [incidence,J]
    rw [Scheme.IdealSheafData.ideal_iSup,iSup_apply,Ideal.span_range_eq_iSup,Ideal.map_iSup]
    congr 1
    funext i
    rw [Ideal.map_span,Set.image_singleton]
    exact row i
  rw [← separate]
  change (RingHom.ker (j.app U.1).hom).comap e.toRingHom = J
  rw [ker]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)

abbrev Graph (R : Type u) [CommRing R] (b : Fin 10) :=
  MvPolynomial (Fin 10) R →+* MvPolynomial (ConeVars.{u} b) R

abbrev equations (H : NineForms R) (b : Fin 10) (φ : Graph R b) :=
  fun i : Fin 4 => φ (cut H b i)

abbrev algebra (H : NineForms R) (b : Fin 10) (φ : Graph R b) :=
  MvPolynomial (ConeVars.{u} b) R ⧸ Ideal.span (Set.range (equations H b φ))

include image in
/-- Eliminate the cone equations by a surjective chart map. The comparison
retains the coefficient homomorphism to the actual ring of sections. -/
theorem presented_chart (φ : Graph R b) (onto : Function.Surjective φ)
    (scalars : ∀ r, φ (C r) = C r) (ker : RingHom.ker φ = coneRelations H b) :
    ∃ e : algebra H b φ ≃+* Γ(Y,subschemeChart j b.succ),
      ((j ≫ projToSpecCoeff R 10).appLE ⊤ (subschemeChart j b.succ) le_top).hom.comp
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom =
      e.toRingHom.comp (algebraMap R (algebra H b φ)) := by
  let I := Ideal.span (Set.range (equations H b φ))
  let f := (Ideal.Quotient.mk I).comp φ
  have same : RingHom.ker f = RingHom.ker (chartPresentation j b.succ) := by
    rw [chart_kernel j H image b,← ker]
    exact PanelE.GenusSeven.Existence.quotientKernel_of_rows φ onto (cut H b)
  obtain ⟨e,agree⟩ := PanelE.GenusNine.exists_presentation_equiv f (chartPresentation j b.succ)
    (Ideal.Quotient.mk_surjective.comp onto) (chartPresentation_surjective _ _) same
  refine ⟨e,RingHom.ext fun r => ?_⟩
  have pin : f (C r) = algebraMap R (algebra H b φ) r :=
    congrArg (Ideal.Quotient.mk I) (scalars r)
  exact (chartPresentation_C j b.succ r).symm.trans ((agree (C r)).symm.trans (congrArg e pin))

end
end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
