import DelPezzo.ClassificationProposal
import DelPezzo.QuadricToPlane
import DelPezzo.BlowupCriterion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ResolutionOfSurfaces (pointBlowUp pointBlowUpToBase)

universe u
namespace DelPezzo

/-- At most two marked plane points satisfy all three incidence conditions. -/
theorem planeGeneralPosition_of_card_le_two (k : Type u) [Field k]
    (S : Finset (AlgebraicGeometry.Proj (polyGrading k 2))) (hS : S.card ≤ 2) :
    PlaneGeneralPosition k S := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hF T hT hc _
    have := Finset.card_le_card hT
    omega
  · intro F hF T hT hc _
    have := Finset.card_le_card hT
    omega
  · intro hc
    omega

private theorem two_point_plane_blowup (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (a b : AlgebraicGeometry.Proj (polyGrading k 2))
    (ha : IsClosed ({a} : Set _)) (hb : IsClosed ({b} : Set _)) (hab : a ≠ b) :
    let t := blowUpToBase (quadricPairIdeal a b ha hb) ≫ projToSpecCoeff k 2
    IsSmoothProjectiveIntegralSurface t ∧ IntrinsicAnticanonicalAmple t ∧
      CanonicalSquareIs t 7 := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let S : Finset P := {a, b}
  have hc : S.card = 2 := Finset.card_pair hab
  have hp : ∀ p ∈ S, IsClosed ({p} : Set P) := by
    intro p h
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ha
    · exact hb
  let closed := OrdinaryCentres.closed_finset S hp
  let I := OrdinaryCentres.finiteIdeal S closed
  have hI : quadricPairIdeal a b ha hb = I := by
    change Scheme.IdealSheafData.vanishingIdeal (⟨({a} : Set P) ∪ {b}, ha.union hb⟩ : Closeds P) =
      Scheme.IdealSheafData.vanishingIdeal (⟨(S : Set P), closed⟩ : Closeds P)
    apply congrArg (Scheme.IdealSheafData.vanishingIdeal (X := P))
    apply SetLike.coe_injective
    change ({a} : Set P) ∪ {b} = (S : Set P)
    ext p
    simp [S, or_comm]
  let t := blowUpToBase I ≫ projToSpecCoeff k 2
  have surface := OrdinaryCentres.finiteBlowup_isSurface (projToSpecCoeff k 2)
    (polynomialPlane_isSmoothProjectiveIntegralSurface k) S closed hp
  have gp := planeGeneralPosition_of_card_le_two k S hc.le
  have dp := (blowupCriterionStatement_proved k S hp (by omega)).2 gp
  have ample : IntrinsicAnticanonicalAmple t :=
    (surface_anticanonical_iff_intrinsic t surface).1 dp.2
  have square : CanonicalSquareIs t 7 := by
    have h := BlowupCriterion.planeBlowup_canonicalSquare k S closed hp
    simpa only [hc, Nat.cast_ofNat, show (9 : ℤ) - 2 = 7 by decide] using h
  let result (J : P.IdealSheafData) : Prop :=
    let s := blowUpToBase J ≫ projToSpecCoeff k 2
    IsSmoothProjectiveIntegralSurface s ∧ IntrinsicAnticanonicalAmple s ∧ CanonicalSquareIs s 7
  change result (quadricPairIdeal a b ha hb)
  rw [hI]
  exact ⟨surface, ample, square⟩

/-- The product of the two polynomial projective lines over k is del Pezzo
of degree eight. Its marked point blowup is the two-point blowup of the plane. -/
theorem projectiveLineProduct_anticanonical (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    let l := projToSpecCoeff k 1
    let s := pullback.fst l l ≫ l
    IntrinsicAnticanonicalAmple s ∧ CanonicalSquareIs s 8 := by
  let l := projToSpecCoeff k 1
  let s := pullback.fst l l ≫ l
  let p := QuadricProduct.markedPoint k
  let hp := QuadricProduct.markedPoint_closed k
  let r := pointBlowUpToBase hp ≫ s
  have hs : IsSmoothProjectiveIntegralSurface s := projectiveLineProduct_surface k
  have hr : IsSmoothProjectiveIntegralSurface r :=
    smoothProjectiveIntegralSurface_pointBlowUp s hs p hp
  obtain ⟨φ, hφ, _, a, b, ha, hb, hab, _, _, e, he⟩ := quadricToPlaneAt_markedPoint k
  let J := quadricPairIdeal a b ha hb
  let t := blowUpToBase J ≫ projToSpecCoeff k 2
  have tri : e.hom ≫ t = r :=
    (Category.assoc e.hom (blowUpToBase J) (projToSpecCoeff k 2)).symm.trans
      ((congrArg (· ≫ projToSpecCoeff k 2) he).trans hφ)
  obtain ⟨ht, hamp, hseven⟩ := two_point_plane_blowup k a b ha hb hab
  have ar : IntrinsicAnticanonicalAmple r := tri ▸ intrinsicAnticanonicalAmple_of_iso e t ht hamp
  have sq : CanonicalSquareIs r 7 := BlowupCriterion.canonicalSquareIsoSurface r t hr ht e tri hseven
  refine ⟨intrinsicAnticanonicalAmple_of_pointBlowUp s hs p hp ar, ?_⟩
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hs.1
  letI : Smooth s := hs.2.1
  letI : IsLocallyNoetherian (pullback l l : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal (pullback l l : Scheme.{u}) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
  letI : CompactSpace (pullback l l : Scheme.{u}) := QuasiCompact.compactSpace_of_compactSpace s
  letI : AlgebraicGeometry.IsProjectiveVariety k r := hr.1
  letI : Smooth r := hr.2.1
  letI : IsLocallyNoetherian (pointBlowUp hp) := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal (pointBlowUp hp) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field r)
  letI : CompactSpace (pointBlowUp hp) := QuasiCompact.compactSpace_of_compactSpace r
  obtain ⟨n, hn, hn'⟩ := canonicalSquare_pointBlowup s hs.2.2 hp
  have hnum : n = 7 := canonicalSquareIs_unique r hn sq
  rw [hnum] at hn'
  exact hn'

/-- Every surface presented over k as the split quadric has ample intrinsic
anticanonical sheaf and intrinsic canonical square eight. -/
theorem classification_of_split_quadric {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface s)
    (hquad : IsSplitQuadricOver s) : IntrinsicAnticanonicalAmple s ∧ CanonicalSquareIs s 8 := by
  obtain ⟨e, he⟩ := hquad
  let l := projToSpecCoeff k 1
  let t := pullback.fst l l ≫ l
  have ht : IsSmoothProjectiveIntegralSurface t := projectiveLineProduct_surface k
  obtain ⟨ha, hn⟩ := projectiveLineProduct_anticanonical k
  exact ⟨he ▸ intrinsicAnticanonicalAmple_of_iso e t ht ha,
    BlowupCriterion.canonicalSquareIsoSurface s t hX ht e he hn⟩

end DelPezzo
