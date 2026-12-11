import StacksFrontier.AlgebraicGeometry.ModuleLimits.FGSubalgebraBaseChange
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import Mathlib.RingTheory.FiniteType

/-!
# Unit 16: Picard classes on a base change descend to a finitely generated subalgebra

For a quasi-compact quasi-separated scheme `X ⟶ Spec R₀` and an `R₀`-algebra `Â`, every finite set
of Picard classes of `X_Â` comes from `X_S` for one finitely generated `R₀`-subalgebra `S ⊆ Â`
(Stacks Tag 0B8W via `exists_fg_subalgebra_isInvertible_pullback_iso`), along the canonical map
`X_Â ⟶ X_S`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply)

section Descent

variable {R₀ Â : Type u} [CommRing R₀] [CommRing Â] [Algebra R₀ Â]
  (X : Scheme.{u}) (f : X ⟶ Spec (.of R₀))

/-- The base change of `X` to a subalgebra. -/
noncomputable abbrev subBC₁₆ (S : Subalgebra R₀ Â) : Scheme.{u} :=
  pullback (Spec.map (CommRingCat.ofHom (algebraMap R₀ S))) f

/-- The base change of `X` to `Â`. -/
noncomputable abbrev fullBC₁₆ (Â : Type u) [CommRing Â] [Algebra R₀ Â] : Scheme.{u} :=
  pullback (Spec.map (CommRingCat.ofHom (algebraMap R₀ Â))) f

theorem specMap_val₁₆ (S : Subalgebra R₀ Â) :
    Spec.map (CommRingCat.ofHom S.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R₀ S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R₀ Â)) := by
  rw [← Spec.map_comp]
  rfl

theorem specMap_inclusion₁₆ {S S' : Subalgebra R₀ Â} (h : S ≤ S') :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R₀ S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R₀ S')) := by
  rw [← Spec.map_comp]
  rfl

/-- The canonical map `X_Â ⟶ X_S`. -/
noncomputable def toSub₁₆ (S : Subalgebra R₀ Â) : fullBC₁₆ X f Â ⟶ subBC₁₆ X f S :=
  pullback.lift (pullback.fst _ f ≫ Spec.map (CommRingCat.ofHom S.val.toRingHom))
    (pullback.snd _ f) (by rw [Category.assoc, specMap_val₁₆, pullback.condition])

/-- The canonical map `X_{S'} ⟶ X_S` for `S ≤ S'`. -/
noncomputable def subMap₁₆ {S S' : Subalgebra R₀ Â} (h : S ≤ S') :
    subBC₁₆ X f S' ⟶ subBC₁₆ X f S :=
  pullback.lift (pullback.fst _ f ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom))
    (pullback.snd _ f) (by rw [Category.assoc, specMap_inclusion₁₆, pullback.condition])

theorem toSub_fst₁₆ (S : Subalgebra R₀ Â) :
    toSub₁₆ X f S ≫ pullback.fst _ f =
      pullback.fst _ f ≫ Spec.map (CommRingCat.ofHom S.val.toRingHom) :=
  pullback.lift_fst _ _ _

theorem toSub_snd₁₆ (S : Subalgebra R₀ Â) :
    toSub₁₆ X f S ≫ pullback.snd _ f = pullback.snd _ f :=
  pullback.lift_snd _ _ _

theorem toSub_subMap₁₆ {S S' : Subalgebra R₀ Â} (h : S ≤ S') :
    toSub₁₆ X f S' ≫ subMap₁₆ X f h = toSub₁₆ X f S := by
  apply pullback.hom_ext
  · rw [Category.assoc, subMap₁₆, pullback.lift_fst, ← Category.assoc, toSub_fst₁₆,
      Category.assoc, ← Spec.map_comp, toSub_fst₁₆]
    rfl
  · rw [Category.assoc, subMap₁₆, pullback.lift_snd, toSub_snd₁₆, toSub_snd₁₆]

/-- **Descent of one Picard class** (Stacks Tag 0B8W). -/
theorem exists_descent₁₆ [CompactSpace X] [QuasiSeparatedSpace X]
    (c : (fullBC₁₆ X f Â).picardGroup) :
    ∃ S : Subalgebra R₀ Â, S.FG ∧
      ∃ a : (subBC₁₆ X f S).picardGroup, pullbackPicardHom (toSub₁₆ X f S) a = c := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq _ _ c
  obtain ⟨S, hS, L', hL', p, h1, h2, ⟨e⟩⟩ :=
    Stacks.FGSubalgebraLimit.exists_fg_subalgebra_isInvertible_pullback_iso X f L
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp hL)
  have hp : p = toSub₁₆ X f S := by
    apply pullback.hom_ext
    · rw [h1, toSub_fst₁₆]
    · rw [h2, toSub_snd₁₆]
  subst hp
  have hL's : Stacks.SheafOfModules.IsInvertible (subBC₁₆ X f S).presheaf
      (subBC₁₆ X f S).ringCatIsSheaf L' :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hL'
  refine ⟨S, hS, (subBC₁₆ X f S).picardClass L' hL's, ?_⟩
  refine (Stacks.SheafOfModules.pullbackPicardHom_picardClass (toSub₁₆ X f S) L' hL's).trans ?_
  exact ((fullBC₁₆ X f Â).picardClass_eq_iff _ _ _ _).2 ⟨e.symm⟩

/-- **Descent of finitely many Picard classes to one finitely generated subalgebra.** -/
theorem exists_descent_finset₁₆ [CompactSpace X] [QuasiSeparatedSpace X]
    (s : Finset (fullBC₁₆ X f Â).picardGroup) :
    ∃ S : Subalgebra R₀ Â, S.FG ∧
      ∀ c ∈ s, ∃ a : (subBC₁₆ X f S).picardGroup, pullbackPicardHom (toSub₁₆ X f S) a = c := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨⊥, Subalgebra.fg_bot, fun c hc => by simp at hc⟩
  · intro c s _ ih
    obtain ⟨S, hS, hSs⟩ := ih
    obtain ⟨S', hS', a', ha'⟩ := exists_descent₁₆ X f c
    refine ⟨S ⊔ S', hS.sup hS', fun d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · refine ⟨pullbackPicardHom (subMap₁₆ X f (le_sup_right : S' ≤ S ⊔ S')) a', ?_⟩
      rw [← pullbackPicardHom_comp_apply, toSub_subMap₁₆]
      exact ha'
    · obtain ⟨a, ha⟩ := hSs d hd
      refine ⟨pullbackPicardHom (subMap₁₆ X f (le_sup_left : S ≤ S ⊔ S')) a, ?_⟩
      rw [← pullbackPicardHom_comp_apply, toSub_subMap₁₆]
      exact ha

end Descent

end FanoThreefolds.PanelF.Claude20261208
