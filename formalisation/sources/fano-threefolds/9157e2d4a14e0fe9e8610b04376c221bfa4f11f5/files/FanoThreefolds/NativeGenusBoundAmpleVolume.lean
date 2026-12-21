import FanoThreefolds.NativeGenusBoundPointNef
import FanoThreefolds.NativeGenusBoundPointJets
import FanoThreefolds.LowGenusNumerics

/-! The possible anticanonical volumes when blowing up a rational point
preserves the Fano condition. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus Flag

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance ampleVolumeTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem jet_cost_cubic (m : ℕ) :
    6 * ((m+3).choose 3 : ℤ) = ((m : ℤ)+1)*(m+2)*(m+3) := by
  have e : 6 * (m+3).choose 3 = (m+1)*(m+2)*(m+3) := by
    calc
      _ = ((m+3).choose 3 * 3) * 2 := by ring
      _ = ((m+2)+1) * ((m+2).choose 2 * 2) := by
        rw [← Nat.add_one_mul_choose_eq (m+2) 2,mul_assoc]
      _ = _ := by
        rw [← Nat.add_one_mul_choose_eq (m+1) 1,Nat.choose_one_right]
        ring
  exact_mod_cast e

private theorem unlimited {d : ℤ} (test : ∀ m : ℕ,
    2 * ((m+2).choose 3 : ℤ) ≤ d + 2 → (m : ℤ)^3 ≤ d) (hd : 68 ≤ d) : False := by
  have many (m : ℕ) (ge : 5 ≤ m) : (m : ℤ)^3 ≤ d := by
    induction m, ge using Nat.le_induction with
    | base =>
      apply test
      rw [show (5+2 : ℕ).choose 3 = 35 by decide]
      omega
    | succ m ge ih =>
      apply test
      have pos : (0 : ℤ) ≤ m - 5 := by omega
      have cost : 2 * ((m+3).choose 3 : ℤ) ≤ d + 2 := by
        linarith only [jet_cost_cubic m,ih,pos,pow_nonneg pos 3,sq_nonneg ((m : ℤ)-5)]
      exact cost
  have large := many d.toNat (by omega)
  have eq : (d.toNat : ℤ) = d := by omega
  rw [eq] at large
  have pos : 0 < d*(d-1)*(d+1) := by
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  linarith only [large,pos]

/-- The remaining even values after imposing arbitrary orders in the
primitive system. -/
theorem remaining_volumes {d : ℤ} (lo : 18 ≤ d) (even : ∃ n : ℤ, d = 2*n)
    (test : ∀ m : ℕ, 2 * ((m+2).choose 3 : ℤ) ≤ d + 2 → (m : ℤ)^3 ≤ d) :
    d = 28 ∨ d = 30 ∨ d = 32 ∨ d = 34 ∨ d = 36 ∨ d = 64 ∨ d = 66 := by
  obtain ⟨n,eq⟩ := even
  have three : 27 ≤ d := by
    have bound := test 3
    norm_num [Nat.choose] at bound
    omega
  have four : 38 ≤ d → 64 ≤ d := by
    have bound := test 4
    norm_num [Nat.choose] at bound
    omega
  have hi : d < 68 := lt_of_not_ge (unlimited test)
  omega

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}

/-- A marked class on the point blowup has cube a³d−b³. -/
theorem marked_cube (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3) (a b : ℤ) :
    letI : IsProper (blowUpToBase p.ker ≫ s) :=
      isProper_of_isProjectiveMorphism _ vx.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    cube (blowUpToBase p.ker ≫ s) dx
      (markedClass p (pointLineClass (sheafDual (canonicalBundle s))) a b) = a^3*d-b^3 := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dy
  let q := blowUpToBase p.ker ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let h := pointLineClass H
  have vol : cube s dy h = d := (class_cube s dy H).trans v.2.2.2
  change cube q dx (markedClass p h a b) = _
  refine ((cube_diag q dx _).trans (point_products s dy p hp nz dx h a b a b a b)).trans ?_
  rw [vol]
  ring

theorem ample_jet_nef (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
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
    MMP.Mori.IsNef k (blowUpToBase p.ker ≫ s)
      (picardRep (markedClass p (pointLineClass (sheafDual (canonicalBundle s))) 1 r)) := by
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
  let q := blowUpToBase p.ker ≫ s
  let B := schemePullbackClassHom (blowUpToBase p.ker) h
  let E := picardClass (exceptionalIdeal p.ker)
  have rank : 2 * sections s h = d+6 := by
    rw [show sections s h = (Module.finrank k (globalSectionsOverField k s H) : ℤ) from
      sections_global s H hH]
    exact (sectionRanks s dy v).1
  have loss : sections s h ≤ sections q (B - (r : ℤ) • E) + ((r+2).choose 3 : ℤ) :=
    point_cost s p hp nz h r
  apply primitive_transform_nef s dy v p nz dx amp e r
  change 2 ≤ sections q ((1 : ℤ) • B - (r : ℤ) • E)
  rw [one_smul]
  omega

/-- In the ample alternative the original volume belongs to seven explicit
even values. The bound uses the primitive system in all multiplicities. -/
theorem ample_volume (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) dx
           Scheme.Modules.IsAmple (blowUp p.ker) (sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s))))
    (e : sheafDual (canonicalBundle (blowUpToBase p.ker ≫ s)) ⊗
      divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
        (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) (lo : 18 ≤ d) :
    d = 28 ∨ d = 30 ∨ d = 32 ∨ d = 34 ∨ d = 36 ∨ d = 64 ∨ d = 66 := by
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let h := pointLineClass H
  let q := blowUpToBase p.ker ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  refine remaining_volumes lo ?_ ?_
  · let t : ℤ := Module.finrank k (globalSectionsOverField k s H)
    have rank : 2*t = d+6 := (sectionRanks s dy v).1
    exact ⟨t-3,by omega⟩
  · intro r cost
    let c := markedClass p h 1 r
    let M := picardRep c
    letI : Stacks.Ample.IsInvertibleModule _ M := isInvertible_picardRep c
    have nef : MMP.Mori.IsNef k q M := ample_jet_nef s dy v p hp nz dx amp e r cost
    have nonneg : 0 ≤ cube q dx (pointLineClass M) := nef_cube q dx M nef
    have cls : pointLineClass M = c := picardClass_picardRep c
    have value : cube q dx c = (1 : ℤ)^3*d - (r : ℤ)^3 := marked_cube s dy v p hp nz dx 1 r
    rw [cls,value,one_pow,one_mul] at nonneg
    exact sub_nonneg.mp nonneg

end FanoThreefolds.PanelE.GenusBound.Point
