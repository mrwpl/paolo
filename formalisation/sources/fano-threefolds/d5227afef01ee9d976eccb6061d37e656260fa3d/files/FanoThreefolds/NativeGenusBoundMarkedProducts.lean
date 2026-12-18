import FanoThreefolds.NativeGenusBoundJetRanks
import FanoThreefolds.NativeGenusBoundResidualRank

/-! The product bound leaves two possible primitive volumes in the
Fano point-blowup branch. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus Flag Products

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance markedProductTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}

set_option maxHeartbeats 600000 in
theorem marked_products (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (nz : p.ker ≠ ⊥) (r : ℕ) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let t := markedClass p (pointLineClass (sheafDual (canonicalBundle s))) 1 r
    let q := blowUpToBase p.ker ≫ s
    ProductIdentity (productMap q (picardRep t)) ∧
      (4 ≤ sections q t → 4 * sections q t - 6 ≤ sections q ((2 : ℤ) • t)) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let q := f ≫ s
  let H := sheafDual (canonicalBundle s)
  letI hH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let t := markedClass p (pointLineClass H) 1 r
  let M := picardRep t
  letI iM : Stacks.Ample.IsInvertibleModule (blowUp p.ker) M := isInvertible_picardRep _
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase p.ker))
  letI : IsProper q := inferInstanceAs (IsProper (f ≫ s))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase p.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^r) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart r
  let P := (Scheme.Modules.pullback f).obj H
  letI := isInvertible_pullbackObj f H
  let D := divisorSheaf (E^r)
  let hD := Stacks.Divisors.isInvertible_invertibleSheaf_picard (E^r)
  have cm : pointLineClass M = t := picardClass_picardRep _
  have eq : pointLineClass M + picardClass (E^r) = pointLineClass P := by
    have cp : schemePullbackClassHom f (pointLineClass H) = pointLineClass P :=
      DelPezzo.CubicPicard.pullbackClass_of_iso f H P hH inferInstance (Iso.refl _)
    rw [cm,Stacks.Divisors.picardClass_pow,← cp]
    change (1 : ℤ) • schemePullbackClassHom f (pointLineClass H) - (r : ℤ) • picardClass E +
        (r : ℤ) • picardClass E = _
    rw [one_smul,sub_add_cancel]
  obtain ⟨e⟩ := ((blowUp p.ker).picardClass_eq_iff _ _ _ _).mp
    ((Stacks.SheafOfModules.picardClass_schemeTensor (blowUp p.ker) M D iM hD).trans eq)
  refine ⟨residual_product_identity s dy v f M (E^r) e,?_⟩
  have h := residual_rank s dy v f M (E^r) e
  rw [cm] at h
  exact h

theorem product_cost_bound (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) dx
           Scheme.Modules.IsAmple (blowUp p.ker) (sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s))))
    (e : sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s)) ⊗
      divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
        (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (r : ℕ) (enough : 2 * ((r+2).choose 3 : ℤ) + 2 ≤ d) :
    4 * (d + 6 - 2 * ((r+2).choose 3 : ℤ)) - 12 ≤
      5*d + 10 - 2 * ((2*r+2).choose 3 : ℤ) := by
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let c := markedClass p (pointLineClass H) 1 r
  let q := blowUpToBase p.ker ≫ s
  obtain ⟨first,second⟩ := marked_two_ranks s dy v p hp nz dx amp e r (by omega)
  change 2 * sections q c = d + 6 - 2 * ((r+2).choose 3 : ℤ) at first
  change 2 * sections q ((2 : ℤ) • c) = 5*d + 10 - 2 * ((2*r+2).choose 3 : ℤ) at second
  have enough' : 4 ≤ sections q c := by omega
  have bound : 4 * sections q c - 6 ≤ sections q ((2 : ℤ) • c) :=
    (marked_products s dy v p nz r).2 enough'
  omega

/-- A Fano blowup of a point in an intrinsic index-one threefold of
genus at least ten can only occur at original volume 34 or 36. -/
theorem ample_volume_pair (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) dx
           Scheme.Modules.IsAmple (blowUp p.ker) (sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s))))
    (e : sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s)) ⊗
      divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
        (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) (lo : 18 ≤ d) :
    d = 34 ∨ d = 36 := by
  have range := ample_volume s dy v p hp nz dx amp e lo
  have three := product_cost_bound s dy v p hp nz dx amp e 3
  have four := product_cost_bound s dy v p hp nz dx amp e 4
  rw [show (3+2 : ℕ).choose 3 = 10 by decide,
    show (2*3+2 : ℕ).choose 3 = 56 by decide] at three
  rw [show (4+2 : ℕ).choose 3 = 20 by decide,
    show (2*4+2 : ℕ).choose 3 = 120 by decide] at four
  omega

end FanoThreefolds.PanelE.GenusBound.Point
