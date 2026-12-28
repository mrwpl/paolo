import RationalCurves.CurveLineDegree
import MiyaokaMori.AlgebraicGeometry.Divisors.LineBundle.DivisorLineBundle
import MiyaokaMori.AlgebraicGeometry.Divisors.Cartier.PointDivisor
import MiyaokaMori.AlgebraicGeometry.Divisors.LineBundle.DivisorLineBundleGenericSection
import MiyaokaMori.AlgebraicGeometry.Divisors.RationalSections.LineCartierPresentationOfFrames

/-! Adapted from MiyaokaMori, Divisors/Degree/LineBundleDegreeEqCartierDivisorDegree.lean
at 19bb10861c147ef393d002cdb03489130b653880 (Apache-2.0).
Use only the local equations and rational-section presentation of a Cartier
divisor. This avoids bringing in the Euler characteristic comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

universe u
open CategoryTheory
namespace RationalCurves.Point
noncomputable section

theorem presentation {k : Type u} [Field k]
    (X : Variety k) (D : CartierDivisor X)
    [AlgebraicGeometry.IsIntegral X.toScheme] [AlgebraicGeometry.IsLocallyNoetherian X.toScheme] :
    ∃ (s : (CartierDivisor.lineBundle D).toModules.presheaf.stalk (genericPoint X.toScheme))
      (P : AlgebraicGeometry.Divisors.LineCartierPresentation
        (⟨X.toScheme, X.toScheme ↘ AlgebraicGeometry.Spec (CommRingCat.of k)⟩ : AlgebraicGeometry.Proj.SchemeOver k)
        (CartierDivisor.lineBundle D).toModules s),
      ∀ x : X.toScheme, P.cartier.coefficient x =
        (CartierDivisor.weilCycle X D :
          AlgebraicGeometry.AlgebraicCycle X.toScheme ℤ) x := by
  classical
  obtain ⟨ι, U, f, hUf, hD⟩ := cartierDivisor_exists_localData X D
  subst hD
  let A := MiyaokaMori.LineCartierPresentationOfFrames.nonemptyPart
    (CartierDivisor.authorLocalData U f hUf)
  let η := genericPoint X.toScheme
  have key : ∀ i : A.index, ∃ t : X.toScheme.rationalFunctionsUnitsSheaf.val.obj (Opposite.op (A.opens i)),
      CartierDivisor.IsLocalEquation (CartierDivisor.ofLocalData U f) (A.opens i) t ∧
      ((@AlgebraicGeometry.Scheme.rationalUnitsSectionToFunctionField X.toScheme _ (A.opens i) i.2 t :
          (X.toScheme.functionField)ˣ) : X.toScheme.functionField) = A.equation i := by
    intro i
    obtain ⟨⟨x, hx⟩⟩ := i.2
    obtain ⟨t, htv, htq⟩ := CartierToWeilLocalSection.local_section_ofLocalData U f hUf x i.1.1 hx
    exact ⟨t, htq, congrArg Units.val htv⟩
  choose t ht hval using key
  have hηmem : ∀ i : A.index, η ∈ A.opens i := fun i =>
    AlgebraicGeometry.Divisors.LineGenericCoordinates.genericPoint_mem_of_nonempty X.toScheme (A.opens i) i.2
  let i₀ : A.index := A.indexAt η
  let s : (CartierDivisor.lineBundle (CartierDivisor.ofLocalData U f)).toModules.presheaf.stalk η :=
    (A.equation i₀ : X.toScheme.presheaf.stalk η) •
      (CartierDivisor.lineBundleModules (CartierDivisor.ofLocalData U f)).presheaf.germ
        (A.opens i₀) η (hηmem i₀) (ht i₀).frame
  have hs : ∀ (i : A.index) (hU : Nonempty (A.opens i)), s =
      (A.equation i : X.toScheme.presheaf.stalk η) •
        (CartierDivisor.lineBundleModules (CartierDivisor.ofLocalData U f)).presheaf.germ
          (A.opens i) η
          (AlgebraicGeometry.Divisors.LineGenericCoordinates.genericPoint_mem_of_nonempty X.toScheme (A.opens i) hU)
          (ht i).frame := by
    intro i hU
    have : Nonempty (A.opens i₀) := i₀.2
    have : Nonempty (A.opens i) := i.2
    have h := (ht i₀).smul_germ_frame_eq (ht i) (hηmem i₀) (hηmem i)
    rw [hval i₀, hval i] at h
    exact h
  obtain ⟨P, hP⟩ := MiyaokaMori.LineCartierPresentationOfFrames.exists_presentation_of_frames
    (⟨X.toScheme, X.toScheme ↘ AlgebraicGeometry.Spec (CommRingCat.of k)⟩ : AlgebraicGeometry.Proj.SchemeOver k)
    (CartierDivisor.lineBundleModules (CartierDivisor.ofLocalData U f)) A
    (fun i => (ht i).frame) (fun i => (ht i).isFrame) s hs
  refine ⟨s, P, fun x => ?_⟩
  rw [hP, A.coefficient_eq_ord_of_mem x (A.indexAt x) (A.indexAt_mem x)]
  exact (CartierDivisor.weilCycle_ofLocalData X U f hUf (A.indexAt x).1.1 x
    (A.indexAt_mem x)).symm

/-- The curve case of the core lemma: `X := C.toVariety`. -/
theorem curve_presentation {k : Type u} [Field k]
    (C : SmoothProjectiveCurve k) (D : CartierDivisor C.toVariety)
    [AlgebraicGeometry.IsIntegral C.toScheme] [AlgebraicGeometry.IsLocallyNoetherian C.toScheme] :
    ∃ (s : (CartierDivisor.lineBundle D).toModules.presheaf.stalk (genericPoint C.toScheme))
      (P : AlgebraicGeometry.Divisors.LineCartierPresentation
        (⟨C.toScheme, C.toScheme ↘ AlgebraicGeometry.Spec (CommRingCat.of k)⟩ : AlgebraicGeometry.Proj.SchemeOver k)
        (CartierDivisor.lineBundle D).toModules s),
      ∀ x : C.toScheme, P.cartier.coefficient x =
        (CartierDivisor.weilCycle C.toVariety D :
          AlgebraicGeometry.AlgebraicCycle C.toScheme ℤ) x :=
  presentation C.toVariety D

/-- The bridge in relational form: the degree relation of `O(D)` holds at `d = deg D`. -/
theorem degree_cartier {k : Type u} [Field k]
    (C : SmoothProjectiveCurve k) (D : CartierDivisor C.toVariety) :
    AlgebraicGeometry.Intersection.HasCurveModuleDegree
      (⟨C.toScheme, C.toScheme ↘ AlgebraicGeometry.Spec (CommRingCat.of k)⟩ : AlgebraicGeometry.Proj.SchemeOver k)
      (CartierDivisor.lineBundle D).toModules (CartierDivisor.degree C D) := by
  letI : AlgebraicGeometry.IsIntegral C.toScheme := SmoothProjectiveCurve.isIntegral C
  letI : AlgebraicGeometry.IsProper
      (C.toScheme ↘ AlgebraicGeometry.Spec (CommRingCat.of k)) :=
    IsProjectiveOver.isProper C.projective
  letI : AlgebraicGeometry.IsNoetherian C.toScheme :=
    AlgebraicGeometry.Intersection.properFieldScheme_isNoetherian
      (C.toScheme ↘ AlgebraicGeometry.Spec (CommRingCat.of k))
  have hdim : topologicalKrullDim C.toScheme ≤ 1 := by rw [C.dim_one]
  obtain ⟨s, P, hP⟩ := curve_presentation C D
  refine ⟨inferInstance, inferInstance, inferInstance, hdim, s, P, ?_⟩
  rw [CartierDivisor.degree_weilCycle]
  change AlgebraicGeometry.AlgebraicCycle.degree (k := k)
    ((P.cartier.zeroCycle hdim : AlgebraicGeometry.Intersection.DimensionCycle C.toScheme 0) :
      AlgebraicGeometry.AlgebraicCycle C.toScheme ℤ) = _
  congr 1
  apply Function.locallyFinsuppWithin.ext
  intro x
  exact hP x

end
end RationalCurves.Point
