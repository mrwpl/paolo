import FanoThreefolds.ClaudeDeformationInvariantsUnit30
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PicardRestrictionPullback
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeRankLocusPullback
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeRankStalkBasis
import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Characterization
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-!
# Unit 31: algebraization of a compatible tower of Picard classes over a complete base

Let `A` be Noetherian and `I`-adically complete, `g : X ⟶ Spec A` proper with `X` locally
Noetherian and `J = I 𝒪_X`. A compatible family of Picard classes `dₙ` on the closed subschemes
`V(J^{n+1})` is the restriction of the class of an invertible module on an open subscheme of `X`
containing `V(J)`.

The representing invertible modules form `Stacks.Coherent.IdealPowerStageModules J`; Unit30
algebraizes them to a finite locally free `𝒢` near `V(J)` with `𝒢|_{V(J)} ≅ ℒ₀`, and `𝒢` has
rank one near `V(J)`. The small lemmas on representing modules are copied from
`Stacks.PuncturedSpectrumPicard` (FormalPicardAlgebraization) to keep the import set small.

This is step E2 of HANDOFF.md.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace FanoThreefolds.PanelF.Claude20261208

open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)
open Stacks.Picard (ofScheme schemePullbackClass picardRepresentative
  classOf_picardRepresentative pullbackClass_classOf)

/-- The invertible module representing a Picard class. -/
noncomputable abbrev classModule₃₁ {Y : Scheme.{u}} (c : ofScheme Y) : Y.Modules :=
  (picardRepresentative Y.toRingedSpace c).obj

theorem nonempty_iso_classModule₃₁_of_schemePullbackClass_eq {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    {c : ofScheme Z} {d : ofScheme Y} (h : schemePullbackClass g c = d) :
    Nonempty ((Scheme.Modules.pullback g).obj (classModule₃₁ c) ≅ classModule₃₁ d) := by
  have key := pullbackClass_classOf g.toLRSHom.toShHom (classModule₃₁ c)
    (picardRepresentative Z.toRingedSpace c).property
  rw [classOf_picardRepresentative] at key
  rw [show schemePullbackClass g c = _ from key, ← classOf_picardRepresentative Y.toRingedSpace d]
    at h
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mp h

theorem isFiniteLocallyFreeOfRank_one_classModule₃₁ {Y : Scheme.{u}} (c : ofScheme Y) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (classModule₃₁ c) 1 :=
  ⟨((Stacks.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one
    (X := Y.toRingedSpace) (classModule₃₁ c)).mp
      (picardRepresentative Y.toRingedSpace c).property).exists_isFiniteLocallyFreeOfRankData⟩

theorem isFiniteLocallyFree_classModule₃₁ {Y : Scheme.{u}} (c : ofScheme Y) :
    Scheme.Modules.IsFiniteLocallyFree (classModule₃₁ c) :=
  have := isFiniteLocallyFreeOfRank_one_classModule₃₁ c
  (Scheme.Modules.isFiniteLocallyFree_iff _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1)

theorem isCoherent_classModule₃₁ {Y : Scheme.{u}} [IsLocallyNoetherian Y] (c : ofScheme Y) :
    _root_.SheafOfModules.IsCoherent.{u} (classModule₃₁ c) :=
  have := (Scheme.Modules.isFiniteLocallyFree_iff _).mp (isFiniteLocallyFree_classModule₃₁ c)
  Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree Y (classModule₃₁ c)

/-- A finite locally free module restricting to an invertible module is invertible near the
image (copy of `Stacks.PuncturedSpectrumPicard.exists_opens_isInvertible_of_pullback_iso`). -/
theorem exists_opens_isInvertible_of_pullback_iso₃₁ {V Y : Scheme.{u}} (G : V.Modules)
    (hG : Scheme.Modules.IsFiniteLocallyFree G) (j : Y ⟶ V) (c : ofScheme Y)
    (e : (Scheme.Modules.pullback j).obj G ≅ classModule₃₁ c) :
    ∃ W : V.Opens, Set.range j.base ⊆ (W : Set V) ∧
      Stacks.SheafOfModules.IsInvertible W.toScheme.toRingedSpace.presheaf
        (Stacks.RingedSpace.structureIsSheaf W.toScheme.toRingedSpace)
        ((Scheme.Modules.pullback W.ι).obj G) := by
  classical
  have hrank (y : Y) : FreeAtPointOfRank G (j.base y) 1 := by
    obtain ⟨U, hxU, I, hI, ⟨eU⟩⟩ := hG (j.base y)
    let eI : I ≃ ULift.{u} (Fin (Nat.card I)) := (Finite.equivFin I).trans Equiv.ulift.symm
    have h1 : FreeAtPointOfRank G (j.base y) (Nat.card I) :=
      freeAtPointOfRank_of_restrict_iso_free G hxU (Nat.card I)
        (eU ≪≫ (_root_.SheafOfModules.freeFunctor (R := U.toScheme.ringCatSheaf)).mapIso
          eI.toIso)
    have h3 : FreeAtPointOfRank (classModule₃₁ c) y (Nat.card I) :=
      freeAtPointOfRank_of_moduleIso e (freeAtPointOfRank_pullback j G y _ h1)
    have h4 : FreeAtPointOfRank (classModule₃₁ c) y 1 :=
      ⟨⊤, trivial, invertibleRank_pullback (⊤ : Y.Opens).ι (classModule₃₁ c) 1
        ((Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_iff _ 1).mp
          (isFiniteLocallyFreeOfRank_one_classModule₃₁ c))⟩
    rwa [← freeAtPointOfRank_unique (classModule₃₁ c) h3 h4]
  let W : V.Opens := ⟨{x | FreeAtPointOfRank G x 1}, isOpen_setOf_freeAtPointOfRank G 1⟩
  refine ⟨W, ?_, ?_⟩
  · exact Set.range_subset_iff.mpr hrank
  · have hpt : ∀ z : W.toScheme, ∃ (U : W.toScheme.Opens) (_ : z ∈ U) (I : Type u),
        Nonempty (I ≃ Fin 1) ∧
        Nonempty (((Scheme.Modules.pullback W.ι).obj G).restrict U.ι ≅
          _root_.SheafOfModules.free.{u} I) := by
      intro z
      obtain ⟨U, hzU, -, he⟩ := exists_restrict_iso_free_le_of_freeAtPointOfRank
        ((Scheme.Modules.pullback W.ι).obj G) z 1 ⊤ trivial
        (freeAtPointOfRank_pullback W.ι G z 1 z.2)
      exact ⟨U, hzU, ULift.{u} (Fin 1), ⟨Equiv.ulift⟩, he⟩
    exact (Stacks.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one
      (X := W.toScheme.toRingedSpace) ((Scheme.Modules.pullback W.ι).obj G)).mpr
      ((Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_iff _ 1).mp
        (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.mk.{u, u, u}
          (Scheme.Modules.exists_isFiniteLocallyFreeOfRankData_of_pointwise _ 1 hpt)))

/-- **Algebraization of compatible Picard classes over a complete Noetherian base.** A
compatible family of Picard classes on the closed subschemes `V(J^{n+1})`, `J = I 𝒪_X`, is the
restriction of a Picard class on an open subscheme of `X` containing `V(J)`. -/
theorem exists_openImmersion_picardClass_of_compatible
    (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of A)) [IsProper g] [IsLocallyNoetherian X]
    (d : (n : ℕ) → ofScheme ((baseIdealSheaf A I g) ^ (n + 1)).subscheme)
    (hd : ∀ n, schemePullbackClass
      (Stacks.Coherent.idealPowerStageSucc (baseIdealSheaf A I g) n) (d (n + 1)) = d n) :
    ∃ (V : Scheme.{u}) (ι : V ⟶ X) (_ : IsOpenImmersion ι)
      (j : ((baseIdealSheaf A I g) ^ (0 + 1)).subscheme ⟶ V) (c : ofScheme V),
      j ≫ ι = ((baseIdealSheaf A I g) ^ (0 + 1)).subschemeι ∧ schemePullbackClass j c = d 0 := by
  classical
  have hLN : ∀ n : ℕ, IsLocallyNoetherian ((baseIdealSheaf A I g) ^ (n + 1)).subscheme :=
    fun n => isLocallyNoetherian_of_isClosedImmersion ((baseIdealSheaf A I g) ^ (n + 1)).subschemeι
  let L : Stacks.Coherent.IdealPowerStageModules (baseIdealSheaf A I g) :=
    { obj := fun n => classModule₃₁ (d n)
      isCoherent := fun n => by
        have := hLN n
        exact isCoherent_classModule₃₁ (d n)
      transitionIso := fun n =>
        (nonempty_iso_classModule₃₁_of_schemePullbackClass_eq _ (hd n)).some }
  obtain ⟨W, j', G, hj', hG, ⟨ej⟩⟩ := exists_isFiniteLocallyFree_of_idealPowerStageModules
    A I g L (fun n => isFiniteLocallyFree_classModule₃₁ (d n))
  obtain ⟨W', hW', hinv⟩ := exists_opens_isInvertible_of_pullback_iso₃₁ G hG j' (d 0) ej
  have hjW : Set.range j'.base ⊆ Set.range W'.ι.base := by rwa [Scheme.Opens.range_ι]
  let j'' := IsOpenImmersion.lift W'.ι j' hjW
  have hj'' : j'' ≫ W'.ι = j' := IsOpenImmersion.lift_fac _ _ _
  let cW : ofScheme W'.toScheme := Stacks.SheafOfModules.picardClass _ _ _ hinv
  have hcW : schemePullbackClass j'' cW = d 0 := by
    refine (pullbackClass_classOf j''.toLRSHom.toShHom _ hinv).trans ?_
    rw [← classOf_picardRepresentative _ (d 0)]
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr
      ⟨(Scheme.Modules.pullbackComp j'' W'.ι).app G ≪≫
        (Scheme.Modules.pullbackCongr hj'').app G ≪≫ ej⟩
  refine ⟨W'.toScheme, W'.ι ≫ W.ι, inferInstance, j'', cW, ?_, hcW⟩
  rw [← Category.assoc, hj'', hj']

end FanoThreefolds.PanelF.Claude20261208
