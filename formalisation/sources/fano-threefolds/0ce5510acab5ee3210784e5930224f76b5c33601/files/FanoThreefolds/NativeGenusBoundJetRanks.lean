import FanoThreefolds.NativeGenusBoundJetExact
import FanoThreefolds.NativeGenusBoundAmpleVolume
import FanoThreefolds.PanelBRestartBoundCombined

/-! Exact dimensions for the powers of a nef marked primitive class. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Ample (tensorPowModule)
open MMP.Mori (degreeOn IsNef)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus Flag

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance jetRanksTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y X : Scheme.{u}}

private theorem interpolate {a b r h e : ℤ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hi : b ≤ a*r)
    (h0 : 0 ≤ h) (nef : 0 ≤ 1*h + (-r)*e) : 0 ≤ a*h + (-b)*e := by
  rcases le_total 0 e with pos | neg
  · linarith only [mul_le_mul_of_nonneg_right hi pos,mul_nonneg a0 nef]
  · exact add_nonneg (mul_nonneg a0 h0) (mul_nonneg_of_nonpos_of_nonpos (by omega) neg)

theorem nef_intermediate (s : X ⟶ Spec (.of k)) [IsProper s] (B E : X.picardGroup)
    (r a b : ℤ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hi : b ≤ a*r)
    (base : IsNef k s (picardRep B)) (last : IsNef k s (picardRep (B - r • E))) :
    IsNef k s (picardRep (a • B - b • E)) := by
  let H := picardRep B
  let D := picardRep E
  let A := picardRep (B - r • E)
  let T := picardRep (a • B - b • E)
  have ch : pointLineClass H = B := picardClass_picardRep _
  have cd : pointLineClass D = E := picardClass_picardRep _
  have ca : pointLineClass A = (1 : ℤ) • pointLineClass H + (-r) • pointLineClass D := by
    rw [ch,cd,one_smul,neg_smul,← sub_eq_add_neg]
    exact picardClass_picardRep _
  have ct : pointLineClass T = a • pointLineClass H + (-b) • pointLineClass D := by
    rw [ch,cd,neg_smul,← sub_eq_add_neg]
    exact picardClass_picardRep _
  intro C i ci intC pr d
  have pos : 0 ≤ degreeOn k s i d.le A := last C i d
  rw [Movable.degree_of_class s i d.le H D A 1 (-r) ca] at pos
  change 0 ≤ degreeOn k s i d.le T
  rw [Movable.degree_of_class s i d.le H D T a (-b) ct]
  exact interpolate a0 b0 hi (base C i d) pos

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 800000 in
theorem marked_power_rank (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) dx
           Scheme.Modules.IsAmple (blowUp p.ker) (sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s))))
    (e : sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s)) ⊗
      divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
        (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (r : ℕ) (cost : 2 * ((r+2).choose 3 : ℤ) ≤ d + 2) (a : ℕ) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let t := markedClass p h 1 r
    sections s ((a : ℤ) • h) = sections (blowUpToBase p.ker ≫ s) ((a : ℤ) • t) +
      ((a*r+2).choose 3 : ℤ) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dy
  let H := sheafDual (canonicalBundle s)
  letI hH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let h := pointLineClass H
  let f := blowUpToBase p.ker
  let q := f ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let B := schemePullbackClassHom f h
  let E := picardClass (exceptionalIdeal p.ker)
  have eq (m : ℕ) : markedClass p h 1 m = B - (m : ℤ) • E := by
    change (1 : ℤ) • B - (m : ℤ) • E = _
    rw [one_smul]
  have hc : 2 * (((0 : ℕ)+2).choose 3 : ℤ) ≤ d + 2 :=
    le_trans (show 2 * (((0 : ℕ)+2).choose 3 : ℤ) ≤ 0 by decide)
      ((show (0 : ℤ) ≤ 2 * ((r+2).choose 3 : ℤ) by positivity).trans cost)
  have base : IsNef k q (picardRep (markedClass p h 1 0)) := ample_jet_nef s dy v p hp nz dx amp e 0 hc
  have last : IsNef k q (picardRep (markedClass p h 1 r)) := ample_jet_nef s dy v p hp nz dx amp e r cost
  have eq0 : markedClass p h 1 0 = B := (eq 0).trans (by rw [Nat.cast_zero,zero_smul,sub_zero])
  rw [eq0] at base
  rw [eq r] at last
  have van (i : ℕ) (hi : i ≤ a*r) :
      Subsingleton (cohomologyOverField k q (picardRep (schemePullbackClassHom f ((a : ℤ) • h) -
        (i : ℤ) • E)) 1) := by
    rw [map_zsmul]
    have nef := nef_intermediate q B E r a i (by omega) (by omega) (by exact_mod_cast hi) base last
    exact Movable.nef_vanishing q dx amp _ nef 1 (by decide)
  have hpow : (a : ℤ) • markedClass p h 1 r =
      schemePullbackClassHom f ((a : ℤ) • h) - ((a*r : ℕ) : ℤ) • E := by
    rw [eq r,map_zsmul,Nat.cast_mul,smul_sub,smul_smul]
  change sections s ((a : ℤ) • h) = sections q ((a : ℤ) • markedClass p h 1 r) + _
  rw [hpow]
  exact exact_point_cost s p hp nz ((a : ℤ) • h) (a*r) van

theorem sections_power (s : X ⟶ Spec (.of k)) (L : X.Modules)
    [i : Stacks.Ample.IsInvertibleModule X L] (n : ℤ) :
    sections s (n • pointLineClass L) =
      (Module.finrank k (globalSectionsOverField k s (tensorPowModule X L n)) : ℤ) := by
  have eq : pointLineClass (tensorPowModule X L n) = n • pointLineClass L :=
    PanelB.DegreeBound.amplePower_picardClass L n
  rw [← eq]
  exact sections_global s (tensorPowModule X L n) inferInstance

/-- The complete linear system at order r and the square of that same line
bundle, with all dimensions taken over the supplied field. -/
theorem marked_two_ranks (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) dx
           Scheme.Modules.IsAmple (blowUp p.ker) (sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s))))
    (e : sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s)) ⊗
      divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
        (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (r : ℕ) (cost : 2 * ((r+2).choose 3 : ℤ) ≤ d + 2) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let t := markedClass p h 1 r
    let q := blowUpToBase p.ker ≫ s
    2 * sections q t = d + 6 - 2 * ((r+2).choose 3 : ℤ) ∧
    2 * sections q ((2 : ℤ) • t) = 5*d + 10 - 2 * ((2*r+2).choose 3 : ℤ) := by
  let H := sheafDual (canonicalBundle s)
  letI hH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let h := pointLineClass H
  let t := markedClass p h 1 r
  let q := blowUpToBase p.ker ≫ s
  have one : 2 * sections s h = d + 6 := by
    rw [show sections s h = (Module.finrank k (globalSectionsOverField k s H) : ℤ) from
      sections_global s H hH]
    exact (sectionRanks s dy v).1
  have two : 2 * sections s ((2 : ℤ) • h) = 5*d + 10 := by
    change 2 * sections s ((2 : ℤ) • pointLineClass H) = _
    rw [sections_power s H 2]
    exact (sectionRanks s dy v).2.1
  have first : sections s ((1 : ℤ) • h) = sections q ((1 : ℤ) • t) + ((1*r+2).choose 3 : ℤ) :=
    marked_power_rank s dy v p hp nz dx amp e r cost 1
  have second : sections s ((2 : ℤ) • h) = sections q ((2 : ℤ) • t) + ((2*r+2).choose 3 : ℤ) :=
    marked_power_rank s dy v p hp nz dx amp e r cost 2
  rw [one_smul,one_smul,one_mul] at first
  change 2 * sections q t = _ ∧ 2 * sections q ((2 : ℤ) • t) = _
  constructor <;> omega

end FanoThreefolds.PanelE.GenusBound.Point
