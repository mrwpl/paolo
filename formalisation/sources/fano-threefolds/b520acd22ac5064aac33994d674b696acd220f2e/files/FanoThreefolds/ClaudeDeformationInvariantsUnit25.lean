import FanoThreefolds.ClaudeDeformationInvariantsUnit23
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PrincipalLayerVanishing
import StacksFrontier.AlgebraicGeometry.Thickenings.IdealSheafCohomologyTransfer

/-!
# Unit 25: formal extension of Picard classes off a fibre of a flat family (light version)

For a closed immersion `i : Z ⟶ Y` cut out by `𝔪 𝒪_Y`, with `g : Y ⟶ Spec R` flat, `R` Noetherian
and `𝔪` maximal, and with `H²(Z₀, 𝒪_{Z₀}) = 0`, every Picard class of `Z` extends compatibly along
all infinitesimal neighbourhoods. The vanishing hypothesis is the only input; it is discharged for
Fano threefolds by `fano_bottomStage_eq_zero_sheafH` (Unit 15). This file deliberately avoids the
Fano import chain (memory budget of the checker).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)

noncomputable local instance hasFiniteBiproducts_schemeModules₂₅ {X : Scheme.{u}} :
    HasFiniteBiproducts (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

noncomputable local instance hasFiniteBiproducts_ringedSpaceModules₂₅ {T : RingedSpace.{u, u}} :
    HasFiniteBiproducts (SheafOfModules.{u} (structureSheafRing T)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

local instance hasExtAbelianSheaf₂₅ (Y : TopCat.{u}) :
    HasExt.{u} (TopCat.Sheaf AddCommGrpCat.{u} Y) :=
  hasExt_of_enoughInjectives _

/-- Cohomology of a finite biproduct vanishes if it vanishes for each summand. -/
theorem eq_zero_sheafH_toSheaf_biproduct₂₅ {T : RingedSpace.{u, u}} {ι : Type} [Fintype ι]
    (P : ι → SheafOfModules.{u} (structureSheafRing T)) (n : ℕ)
    (hP : ∀ j, ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (structureSheafRing T)).obj (P j)) n, y = 0)
    (y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (structureSheafRing T)).obj (⨁ P)) n) : y = 0 := by
  let F := SheafOfModules.toSheaf (structureSheafRing T)
  have key : 𝟙 (F.obj (⨁ P)) =
      ∑ j, F.map (biproduct.π P j) ≫ F.map (biproduct.ι P j) := by
    rw [← F.map_id, ← biproduct.total, F.map_sum]
    simp only [F.map_comp]
  have hy : y = ∑ j, (y.comp (Abelian.Ext.mk₀ (F.map (biproduct.π P j))) (add_zero n)).comp
      (Abelian.Ext.mk₀ (F.map (biproduct.ι P j))) (add_zero n) := by
    conv_lhs => rw [← Abelian.Ext.comp_mk₀_id y, key]
    rw [Abelian.Ext.mk₀_sum, Abelian.Ext.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
  rw [hy]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hP j (y.comp _ _), Abelian.Ext.zero_comp]

/-- **Formal extension of Picard classes off a fibre of a flat family**, given
`H²(Z₀, 𝒪_{Z₀}) = 0`. -/
theorem exists_isCompatiblePullback_of_flat {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    {R : Type u} [CommRing R] [IsNoetherianRing R] (𝔪 : Ideal R) [𝔪.IsMaximal]
    (g : Y ⟶ Spec (.of R)) [Flat g] (hker : i.ker = baseIdealSheaf R 𝔪 g)
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf
        (Stacks.Thickenings.nthOrderInfinitesimalNeighbourhood i 0).ringCatSheaf).obj
          (Stacks.PuncturedSpectrumPicard.bottomStructureSheaf i)) 2, y = 0)
    (c₀ : Stacks.Picard.ofScheme (Stacks.Thickenings.nthOrderInfinitesimalNeighbourhood i 0)) :
    ∃ c : (n : ℕ) → Stacks.Picard.ofScheme
        ((Stacks.PuncturedSpectrumPicard.infinitesimalTower i).obj n),
      c 0 = c₀ ∧ Stacks.PuncturedSpectrumPicard.IsCompatiblePullback
        (Stacks.PuncturedSpectrumPicard.infinitesimalTower i) c := by
  choose N e using fun n => exists_towerLayerFreeIso 𝔪 i g hker n
  refine Stacks.PuncturedSpectrumPicard.exists_isCompatiblePullback_infinitesimalTower i
    (fun n x => ?_) c₀
  exact Stacks.Thickenings.forall_eq_zero_cohomology_idealAddSheafOnSub_of_iso
    (Stacks.Thickenings.nthOrderSucc i n)
    (Stacks.Thickenings.nthOrderSucc_isFirstOrderThickening i n) (e n).some
    (eq_zero_sheafH_toSheaf_biproduct₂₅ (ι := Fin (N n)) _ 2 fun _ =>
      Stacks.Cohomology.ClosedImmersion.eq_zero_sheafH_pushforward
        (Stacks.Thickenings.nthOrderBottom i n)
        (Stacks.PuncturedSpectrumPicard.bottomStructureSheaf i) 2 h0) x

end FanoThreefolds.PanelF.Claude20261208
