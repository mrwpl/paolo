import FanoThreefolds.ClaudeDeformationInvariantsUnit31
import FanoThreefolds.ClaudeDeformationInvariantsUnit25

/-!
# Unit 32: Picard classes of a fibre extend to a neighbourhood (complete base)

Let `A` be Noetherian, `𝔪` maximal, `A` `𝔪`-adically complete, `g : Y ⟶ Spec A` flat and proper,
`Y` locally Noetherian and `i : Z ⟶ Y` a closed immersion cut out by `𝔪 𝒪_Y`. If
`H²(Z, 𝒪_Z) = 0`, every Picard class of `Z` (in the spelling of the bottom infinitesimal stage)
is the restriction of a Picard class on an open subscheme of `Y` containing `Z`.

Proof: Unit25 extends the class along the infinitesimal tower; the stages are identified with the
closed subschemes `V(J^{n+1})` (`stageHom₃₂`); Unit31 algebraizes.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace FanoThreefolds.PanelF.Claude20261208

open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClass_comp)
open Stacks.Thickenings (nthOrderToBase nthOrderSucc nthOrderInfinitesimalNeighbourhood)

theorem ker_nthOrderToBase₃₂ {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (J : Y.IdealSheafData) (hJ : i.ker = J) (n : ℕ) :
    (nthOrderToBase i n).ker = J ^ (n + 1) := by
  have h := Stacks.Algebraization.ker_nthInfinitesimalNeighbourhoodι i n
  rw [hJ] at h
  exact h

theorem isClosedImmersion_nthOrderToBase₃₂ {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (n : ℕ) : IsClosedImmersion (nthOrderToBase i n) :=
  Stacks.Algebraization.isClosedImmersion_nthInfinitesimalNeighbourhoodι i n

/-- The identification of the `n`-th infinitesimal neighbourhood with `V(J^{n+1})`. -/
noncomputable def stageHom₃₂ {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (J : Y.IdealSheafData) (hJ : i.ker = J) (n : ℕ) :
    nthOrderInfinitesimalNeighbourhood i n ⟶ (J ^ (n + 1)).subscheme :=
  IsClosedImmersion.lift (J ^ (n + 1)).subschemeι (nthOrderToBase i n)
    (by rw [Scheme.IdealSheafData.ker_subschemeι, ker_nthOrderToBase₃₂ i J hJ])

theorem stageHom₃₂_subschemeι {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (J : Y.IdealSheafData) (hJ : i.ker = J) (n : ℕ) :
    stageHom₃₂ i J hJ n ≫ (J ^ (n + 1)).subschemeι = nthOrderToBase i n :=
  IsClosedImmersion.lift_fac _ _ _

theorem isIso_stageHom₃₂ {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (J : Y.IdealSheafData) (hJ : i.ker = J) (n : ℕ) : IsIso (stageHom₃₂ i J hJ n) := by
  have := isClosedImmersion_nthOrderToBase₃₂ i n
  exact IsClosedImmersion.isIso_of_ker_eq (nthOrderToBase i n) (J ^ (n + 1)).subschemeι
    (stageHom₃₂ i J hJ n) (stageHom₃₂_subschemeι i J hJ n)
    (by rw [Scheme.IdealSheafData.ker_subschemeι, ker_nthOrderToBase₃₂ i J hJ])

theorem stageHom₃₂_comp {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (J : Y.IdealSheafData) (hJ : i.ker = J) (n : ℕ) :
    stageHom₃₂ i J hJ n ≫ Stacks.Coherent.idealPowerStageSucc J n =
      nthOrderSucc i n ≫ stageHom₃₂ i J hJ (n + 1) := by
  rw [← cancel_mono (J ^ (n + 1 + 1)).subschemeι, Category.assoc,
    Stacks.Coherent.idealPowerStageSucc_subschemeι, stageHom₃₂_subschemeι, Category.assoc,
    stageHom₃₂_subschemeι, Stacks.Thickenings.nthOrderSucc_toBase]

/-- Pulling back along an isomorphism and then its inverse is the identity on Picard classes. -/
theorem schemePullbackClass_hom_inv₃₂ {X Y : Scheme.{u}} (s : X ⟶ Y) [IsIso s]
    (x : ofScheme X) : schemePullbackClass s (schemePullbackClass (inv s) x) = x := by
  rw [schemePullbackClass_comp, IsIso.hom_inv_id, Stacks.Picard.schemePullbackClass_id]

/-- **Extension of Picard classes off a fibre, over a complete Noetherian base.** -/
theorem exists_open_picardClass_extension_of_complete {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] {A : Type u} [CommRing A] [IsNoetherianRing A] (𝔪 : Ideal A)
    [𝔪.IsMaximal] [IsAdicComplete 𝔪 A] (g : Y ⟶ Spec (.of A)) [Flat g] [IsProper g]
    [IsLocallyNoetherian Y] (hker : i.ker = baseIdealSheaf A 𝔪 g)
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf
        (Stacks.Thickenings.nthOrderInfinitesimalNeighbourhood i 0).ringCatSheaf).obj
          (Stacks.PuncturedSpectrumPicard.bottomStructureSheaf i)) 2, y = 0)
    (c₀ : ofScheme (nthOrderInfinitesimalNeighbourhood i 0)) :
    ∃ (V : Scheme.{u}) (ι : V ⟶ Y) (_ : IsOpenImmersion ι)
      (j : nthOrderInfinitesimalNeighbourhood i 0 ⟶ V) (c : ofScheme V),
      j ≫ ι = nthOrderToBase i 0 ∧ schemePullbackClass j c = c₀ := by
  obtain ⟨c, hc0, hc⟩ := exists_isCompatiblePullback_of_flat i 𝔪 g hker h0 c₀
  have hI : ∀ n, IsIso (stageHom₃₂ i _ hker n) := fun n => isIso_stageHom₃₂ i _ hker n
  let d : (n : ℕ) → ofScheme ((baseIdealSheaf A 𝔪 g) ^ (n + 1)).subscheme :=
    fun n => schemePullbackClass (inv (stageHom₃₂ i _ hker n)) (c n)
  have hd : ∀ n, schemePullbackClass
      (Stacks.Coherent.idealPowerStageSucc (baseIdealSheaf A 𝔪 g) n) (d (n + 1)) = d n := by
    intro n
    change schemePullbackClass _ (schemePullbackClass (inv (stageHom₃₂ i _ hker (n + 1)))
      (c (n + 1))) = schemePullbackClass (inv (stageHom₃₂ i _ hker n)) (c n)
    have hsq : Stacks.Coherent.idealPowerStageSucc (baseIdealSheaf A 𝔪 g) n ≫
        inv (stageHom₃₂ i _ hker (n + 1)) =
        inv (stageHom₃₂ i _ hker n) ≫ nthOrderSucc i n := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, stageHom₃₂_comp, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]
    refine (schemePullbackClass_comp _ _ _).trans ?_
    rw [hsq]
    exact (schemePullbackClass_comp _ _ _).symm.trans (congrArg _ (hc n))
  obtain ⟨V, ι, hι, j, cV, hj, hcV⟩ :=
    exists_openImmersion_picardClass_of_compatible A 𝔪 g d hd
  refine ⟨V, ι, hι, stageHom₃₂ i _ hker 0 ≫ j, cV, ?_, ?_⟩
  · rw [Category.assoc, hj, stageHom₃₂_subschemeι]
  · rw [← schemePullbackClass_comp, hcV]
    exact (schemePullbackClass_hom_inv₃₂ (stageHom₃₂ i _ hker 0) (c 0)).trans hc0

end FanoThreefolds.PanelF.Claude20261208
