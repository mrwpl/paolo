import Negativity.ProjectiveChartOverBase
import Mathlib.RingTheory.Localization.Away.Basic

/-! Integrality of the two affine coordinate rings of the standard Proj line. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

/-- A degree-zero homogeneous localization of the polynomial domain is a
domain whenever the element inverted is nonzero. -/
theorem homogeneousLocalizationAway_isDomain {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) :
    IsDomain (HomogeneousLocalization.Away (standardGrading k) f) := by
  letI : IsDomain (Localization.Away f) := Localization.Away.isDomain hf
  let valHom : HomogeneousLocalization.Away (standardGrading k)
      f →+* Localization.Away f :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := HomogeneousLocalization.val_mul
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }
  exact Function.Injective.isDomain valHom
    (HomogeneousLocalization.val_injective _)

/-- The homogeneous degree-zero localization at either projective coordinate
is a domain. This supplies the algebraic input for integral Proj charts. -/
theorem projectiveChartRing_isDomain {k : Type u} [Field k] (i : Fin 2) :
    IsDomain (HomogeneousLocalization.Away (standardGrading k)
      (MvPolynomial.X i)) :=
  homogeneousLocalizationAway_isDomain _ (by simp)

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Either standard affine chart of `P¹ₖ` is an integral scheme. -/
theorem projectiveBasicOpen_isIntegral {k : Type u} [Field k] (i : Fin 2) :
    IsIntegral ((Proj.basicOpen (standardGrading k) (MvPolynomial.X i)).toScheme) := by
  letI : IsDomain (HomogeneousLocalization.Away (standardGrading k)
      (MvPolynomial.X i)) := projectiveChartRing_isDomain i
  haveI : IsIntegral (Spec (.of (HomogeneousLocalization.Away (standardGrading k)
      (MvPolynomial.X i)))) := inferInstance
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  exact IsIntegral.of_isIso
    (Proj.basicOpenIsoSpec (standardGrading k) (MvPolynomial.X i)
      (X_mem_one i) (by decide)).inv

/-- The two standard affine opens cover the actual Proj line. -/
theorem projectiveLine_basicOpen_cover {k : Type u} [Field k] :
    (⨆ i : Fin 2, Proj.basicOpen (standardGrading k) (MvPolynomial.X i)) = ⊤ := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  apply Proj.iSup_basicOpen_eq_top' (standardGrading k) (MvPolynomial.X :
    Fin 2 → MvPolynomial (Fin 2) k)
  · intro i
    exact ⟨1, X_mem_one i⟩
  · let S := Algebra.adjoin ((standardGrading k) 0)
      (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k))
    change S = ⊤
    refine top_unique fun p hp => ?_
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r =>
        have hC : (MvPolynomial.C r : MvPolynomial (Fin 2) k) =
            algebraMap ((standardGrading k) 0) (MvPolynomial (Fin 2) k)
              (degreeZeroRingEquiv k r) := rfl
        rw [hC]
        exact S.algebraMap_mem _
    | add p q hp hq => exact S.add_mem hp hq
    | mul_X p i hp =>
        exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

/-- The standard projective line is reduced, by its two integral affine
charts and the local character of reducedness. -/
theorem projectiveLine_isReduced {k : Type u} [Field k] :
    IsReduced (projectiveLine k) := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  let Ω : Fin 2 → (projectiveLine k).Opens := fun i =>
    Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  have hΩ : TopologicalSpace.IsOpenCover Ω := by
    simpa [TopologicalSpace.IsOpenCover, Ω] using
      (projectiveLine_basicOpen_cover (k := k))
  let 𝒰 := (projectiveLine k).openCoverOfIsOpenCover Ω hΩ
  haveI : ∀ i, IsReduced (𝒰.X i) := by
    intro i
    change IsReduced ((Proj.basicOpen (standardGrading k)
      (MvPolynomial.X i : MvPolynomial (Fin 2) k)).toScheme)
    letI : IsIntegral ((Proj.basicOpen (standardGrading k)
      (MvPolynomial.X i : MvPolynomial (Fin 2) k)).toScheme) :=
      projectiveBasicOpen_isIntegral i
    infer_instance
  exact IsReduced.of_openCover (projectiveLine k) 𝒰

end Negativity
