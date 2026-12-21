import FanoThreefolds.NativeGenusBoundPencilNef
import FanoThreefolds.IntrinsicFixedDivisors
import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive

/-! Restoring a fixed divisor supported on a prescribed closed subset. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open MMP.Mori (degreeOn IsNef)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance nefFixedTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C : Scheme.{u}}

theorem degree_of_class (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : C ⟶ X) [IsClosedImmersion i] [IsIntegral C] (d : topologicalKrullDim C ≤ 1)
    (H A L : X.Modules) [Stacks.Ample.IsInvertibleModule X H] [Stacks.Ample.IsInvertibleModule X A]
    [Stacks.Ample.IsInvertibleModule X L] (m n : ℤ)
    (eq : pointLineClass L = m • pointLineClass H + n • pointLineClass A) :
    degreeOn k p i d L = m * degreeOn k p i d H + n * degreeOn k p i d A := by
  letI := inv_combination H A m n
  obtain ⟨e⟩ := (X.picardClass_eq_iff L (combination H A m n) _ _).mp
    (eq.trans (combination_class H A m n).symm)
  exact (MMP.Mori.degreeOn_eq_of_iso k p i d e).trans (degree_combination H A m n p i d)

private theorem fixed_support [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (F : Closeds X)
    (outside : ∀ (P : X.IdealSheafData) (_ : IsIntegral P.subscheme),
      topologicalKrullDim P.subscheme = 2 → ¬ P.support ≤ F →
        ∃ w : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H w ≠ 0)
    (B : X.IdealSheafData) (cart : IsEffectiveCartierDivisor B)
    (fixed : ∀ w : Γ(H, ⊤), B.support ≤ (zeroScheme X H w).support) :
    B.support ≤ F := by
  have gen : genericPoints B.subscheme ⊆ B.subschemeι ⁻¹' (F : Set X) := by
    intro x hx
    let y := B.subschemeι x
    let P := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))
    obtain ⟨intP,dP⟩ := fixedCartier_genericSurface p dx B cart x hx
    letI : IsIntegral P.subscheme := intP
    have eq : P.subschemeι (genericPoint P.subscheme) = y :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure y
    change y ∈ F
    by_contra no
    obtain ⟨w,nz⟩ := outside P intP dP (fun inc => no
      (show y ∈ F by rw [←eq]; exact inc (genericPoint P.subscheme).2))
    have live := fixedPrime_nonvanishing P H w nz
    rw [eq] at live
    exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H w y).mp live (fixed w x.2)
  have all := closure_minimal gen (F.isClosed.preimage B.subschemeι.continuous)
  rw [genericPoints.closure] at all
  intro y hy
  exact all (Set.mem_univ (⟨y,hy⟩ : B.subscheme))

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 550000 in
theorem nef_without_fixed_surfaces (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dx : topologicalKrullDim X = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible p dx
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle p)))
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (u : Γ(M, ⊤)) (nz : u ≠ 0)
    (free : ∀ P : X.IdealSheafData, IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
      ∃ v : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M v ≠ 0) :
    IsNef k p M := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p vx.isProjective
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  let D := zeroScheme X M u
  letI eff : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero M u nz
  obtain ⟨v,_,reg⟩ := fixedCartier_regularSection p dx M ⟨u,nz⟩ free D eff
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i M
  let w := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i M v)
  let Z := zeroScheme D.subscheme G (w.eval (op ⊤))
  letI : IsEffectiveCartierDivisor Z :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G w).mpr reg
  have pull : Z = (zeroScheme X M v).comap i := by
    dsimp only [Z,w]
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i M v
  have dD : topologicalKrullDim D.subscheme ≤ 2 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p (𝟙 X) 2 dx.le D
  have dZ : topologicalKrullDim Z.subscheme ≤ 1 :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p i 1 dD Z
  have ker : (Z.subschemeι ≫ i).ker = D ⊔ zeroScheme X M v := by
    rw [Scheme.Hom.ker_comp,Z.ker_subschemeι,pull,
      Stacks.IdealSheaf.map_comap_of_isClosedImmersion,show i.ker = D from D.ker_subschemeι,sup_comm]
  refine pencil_nef p dx amp M u v nz ?_
  change topologicalKrullDim ((D ⊔ zeroScheme X M v).support : Set X) ≤ 1
  rw [←ker,Scheme.Hom.support_ker,(Z.subschemeι ≫ i).isClosedEmbedding.isClosed_range.closure_eq]
  exact (topologicalKrullDim_range_eq (Z.subschemeι ≫ i)).le.trans dZ

set_option maxHeartbeats 850000 in
/-- Fixed surfaces are allowed if they are all contained in a closed set
on whose integral curves the original line bundle has nonnegative degree. -/
theorem nef_away_from_fixed (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [Smooth p]
    (dx : topologicalKrullDim X = 3)
    (amp : letI := PanelG.threefoldAnticanonicalInvertible p dx
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle p)))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (u : Γ(H, ⊤)) (nz : u ≠ 0)
    (F : Closeds X)
    (outside : ∀ (P : X.IdealSheafData) (_ : IsIntegral P.subscheme),
      topologicalKrullDim P.subscheme = 2 → ¬ P.support ≤ F →
        ∃ w : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H w ≠ 0)
    (inside : ∀ (I : X.IdealSheafData) (_ : IsIntegral I.subscheme)
      (d : topologicalKrullDim I.subscheme = 1), I.support ≤ F → 0 ≤ degreeOn k p I.subschemeι d.le H) :
    IsNef k p H := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p vx.isProjective
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := ⟨⟩
  let t := Stacks.SheafOfModules.sectionsOfTop H u
  obtain ⟨B,eff,M,inv,e,bij,prod,moves⟩ := exists_fixedResidualSystem
    (isRegular_of_smooth_over_field p) H t ((Stacks.SheafOfModules.sectionsOfTop_eval_top H u).trans_ne nz)
  letI := eff
  letI := inv
  obtain ⟨a,ha⟩ := bij.surjective u
  have ne : a ≠ 0 := by
    intro z
    apply nz
    rw [←ha,z,map_zero]
  have nef := nef_without_fixed_surfaces p dx amp M a ne (fixedResidual_detects_surfaces p dx M moves)
  have fixed : ∀ w : Γ(H, ⊤), B.support ≤ (zeroScheme X H w).support := by
    intro w
    obtain ⟨b,rfl⟩ := bij.surjective w
    by_cases hb : b = 0
    · rw [hb,map_zero,AlgebraicGeometry.zeroScheme_zero,Scheme.IdealSheafData.support_bot]
      exact le_top
    · rw [prod b hb,Scheme.IdealSheafData.support_mul]
      exact le_sup_left
  have sub := fixed_support p dx H F outside B eff fixed
  apply nef_of_ideals
  intro I intI d
  let D := divisorSheaf B
  letI : Stacks.Ample.IsInvertibleModule X D := Stacks.Divisors.isInvertible_divisorSheaf B
  have total : degreeOn k p I.subschemeι d.le H =
      degreeOn k p I.subschemeι d.le M + degreeOn k p I.subschemeι d.le D := by
    have cls : pointLineClass M + pointLineClass D = pointLineClass H :=
      (Stacks.SheafOfModules.picardClass_schemeTensor X M D _ _).symm.trans
        ((X.picardClass_eq_iff _ _ _ _).mpr ⟨e⟩)
    have r := degree_of_class p I.subschemeι d.le M D H 1 1
      (by rw [one_smul,one_smul]; exact cls.symm)
    simpa only [one_mul] using r
  rcases lt_or_ge (degreeOn k p I.subschemeι d.le D) 0 with neg|pos
  · apply inside I intI d
    refine le_trans ?_ sub
    intro x hx
    have hit := negative_in_zero (I.subschemeι ≫ p) d.le I.subschemeι D neg
      (Stacks.Divisors.divisorSheafGlobalSection B) (⟨x,hx⟩ : I.subscheme)
    unfold D at hit
    rw [Stacks.Divisors.zeroScheme_canonicalSection] at hit
    exact hit
  · exact (add_nonneg (nef I.subscheme I.subschemeι d) pos).trans_eq total.symm

end FanoThreefolds.PanelE.GenusBound.Movable
