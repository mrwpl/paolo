import FanoThreefolds.NativeGenusBoundImageThickening
import FanoThreefolds.PanelERamificationPicard
import FanoThreefolds.CubicPicardAlgebraization
import FanoThreefolds.IntrinsicFixedDivisors

open AlgebraicGeometry CategoryTheory
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClassHom schemePullbackClass_comp
  picardRepresentative classOf_picardRepresentative)
open Stacks.Coherent (IdealPowerStageModules idealPowerStageSucc idealPowerStageSucc_subschemeι)

universe u

namespace FanoThreefolds.PanelE.GenusBound.ImageRoots

/-! Algebraize a compatible sequence of roots and use injectivity of
restriction to test the ambient class with an integral functional. -/

private theorem ambient_class_for_root_at_stage_zero {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProperVariety k s] [Smooth s]
    (dim : (3 : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (ample : Scheme.Modules.IsAmple X (Stacks.Divisors.divisorSheaf D))
    (a : ofScheme X) (m : ℤ) (hm : m ≠ 0) (b : ofScheme (D ^ (0+1)).subscheme)
    (hb : m • b = schemePullbackClass (D ^ (0+1)).subschemeι a) :
    ∃ x : ofScheme X, schemePullbackClass (D ^ (0+1)).subschemeι x = b := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := (quasiCompact_iff_compactSpace s).1 inferInstance
  letI : IsNoetherian X := ⟨⟩
  let P (n : ℕ) := (D ^ (n+1)).subscheme
  let A (n : ℕ) := schemePullbackClass (D ^ (n+1)).subschemeι a
  let R (n : ℕ) := {y : ofScheme (P n) // m • y = A n}
  have step (n : ℕ) (w : R n) :
      ∃ w' : R (n+1), schemePullbackClass (idealPowerStageSucc D n) w'.1 = w.1 := by
    let i := idealPowerStageSucc D n
    let p := (D ^ (n+1)).subschemeι ≫ s
    let φ := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
    have u : IsUnit (m : Γ(P n, ⊤)) := by
      simpa only [map_intCast] using ((isUnit_iff_ne_zero).2
        (Int.cast_ne_zero.mpr hm : (m : k) ≠ 0)).map φ
    have eqn : m • w.1 = schemePullbackClass i (A (n+1)) := by
      rw [w.2]
      dsimp only [A, i]
      rw [schemePullbackClass_comp (idealPowerStageSucc D n) (D ^ (n+1+1)).subschemeι a,
        idealPowerStageSucc_subschemeι D n]
    obtain ⟨z, hz, hpow⟩ := lift_across_thickening i
      ((idealPowerThickeningTower D).isFirstOrderThickening n).isThickening m u _ _ eqn
    exact ⟨⟨z, hpow⟩, hz⟩
  let c : (n : ℕ) → R n := Nat.rec ⟨b, hb⟩ (fun n w => (step n w).choose)
  have comp (n : ℕ) : schemePullbackClass (idealPowerStageSucc D n) (c (n+1)).1 = (c n).1 :=
    (step n (c n)).choose_spec
  let line (n : ℕ) : (P n).Modules := (picardRepresentative _ (c n).1).obj
  have inv (n : ℕ) : Stacks.SheafOfModules.IsInvertible (P n).presheaf
      (P n).ringCatSheaf.2 (line n) := (picardRepresentative _ (c n).1).property
  have stepIso (n : ℕ) :
      Nonempty ((Scheme.Modules.pullback (idealPowerStageSucc D n)).obj (line (n+1)) ≅ line n) :=
    (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _
      (Stacks.RingedSpace.modulePullback_isInvertible_of (idealPowerStageSucc D n).toLRSHom.toShHom
        _ (inv (n+1))) (inv n)).1
        ((comp n).trans (classOf_picardRepresentative _ (c n).1).symm)
  let M : IdealPowerStageModules D := {
    obj := line
    isCoherent n := @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _
      (isLocallyNoetherian_of_isClosedImmersion (D ^ (n+1)).subschemeι) _ (inv n)
    transitionIso n := (stepIso n).some }
  have free (n : ℕ) : Scheme.Modules.IsFiniteLocallyFree (M.obj n) := by
    let Y := P n
    letI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (line n) :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (inv n)
    letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (line n) 1 :=
      AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible Y (line n)
    exact (Scheme.Modules.isFiniteLocallyFree_iff _).2
      (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (line n) 1)
  have reg := isRegular_of_smooth_over_field s
  have sk := (isCohenMacaulay_iff_forall_hasPropertySk X).1 (isCohenMacaulay_of_isRegular reg) 3
  refine exists_ambient_picardClass_of_idealPowerStageModules s D ample sk dim ?_ b M free
    ⟨Iso.refl _⟩
  intro x
  letI := isRegularLocalRing_stalk_of_smooth_over_field s x
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

/-- Over the original characteristic-zero field, the image of restriction of
actual line bundles to an ample Cartier divisor in a smooth proper variety of
dimension at least three is saturated for every nonzero integer. -/
theorem saturated {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProperVariety k s] [Smooth s]
    (dim : (3 : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (ample : Scheme.Modules.IsAmple X (Stacks.Divisors.divisorSheaf D))
    (m : ℤ) (hm : m ≠ 0) (b : ofScheme D.subscheme)
    (h : m • b ∈ Set.range (schemePullbackClass D.subschemeι)) :
    b ∈ Set.range (schemePullbackClass D.subschemeι) := by
  obtain ⟨a, ha⟩ := h
  have tower : ∀ (b₀ : ofScheme (D ^ (0+1)).subscheme),
      m • b₀ = schemePullbackClass (D ^ (0+1)).subschemeι a →
      ∃ x : ofScheme X, schemePullbackClass (D ^ (0+1)).subschemeι x = b₀ :=
    ambient_class_for_root_at_stage_zero s dim D ample a m hm
  have eqD : D ^ (0+1) = D := pow_one D
  rw [eqD] at tower
  exact tower b ha.symm

private theorem product_ne_one (m n : ℤ) (large : 1 < m) : m * n ≠ 1 := by
  intro e
  by_cases hn : n ≤ 0
  · have z := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) hn
    omega
  · have z := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ n by omega) (show 0 ≤ m by omega)
    rw [mul_one] at z
    omega

/-- A functional taking value one on the ambient class rules out
proper integral roots on any nonempty ample hyperplane. -/
theorem no_root {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D] [Nonempty D.subscheme]
    (amp : Scheme.Modules.IsAmple X (Stacks.Divisors.divisorSheaf D))
    (a : X.picardGroup) (l : X.picardGroup →+ ℤ) (unit : l a = 1)
    (m : ℤ) (large : 1 < m) (b : D.subscheme.picardGroup) :
    m • b ≠ schemePullbackClassHom D.subschemeι a := by
  intro equation
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  letI : IsProperVariety k s := (isProperVariety_iff k s).2 ⟨vx.toIsVariety,inferInstance⟩
  let R := schemePullbackClassHom D.subschemeι
  have inj : Function.Injective R := by
    intro x y same
    apply RamificationPicard.injective_ramificationRestriction s dx D amp inferInstance
    rw [← schemePullbackClass_eq_pullbackPicardHom,← schemePullbackClass_eq_pullbackPicardHom]
    exact same
  obtain ⟨x,hx⟩ := saturated s dx.ge D amp m (by omega) b ⟨a,equation.symm⟩
  have bx : R x = b := hx
  have pow : m • x = a := inj ((map_zsmul R m x).trans ((congrArg (m • ·) bx).trans equation))
  have num : m * l x = 1 := by
    have eq := (congrArg l pow).trans unit
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id] at eq
    exact eq
  exact product_ne_one m (l x) large num

end FanoThreefolds.PanelE.GenusBound.ImageRoots
