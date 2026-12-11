import FanoThreefolds.ClaudeDeformationInvariantsUnit20
import FanoThreefolds.ClaudeDeformationInvariantsUnit21
import FanoThreefolds.ClaudeDeformationInvariantsUnit22
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Unit 23: the layers of the infinitesimal tower of a fibre of a flat family are free

Let `g : X ⟶ Spec R` be flat, `R` Noetherian, `𝔪 ⊆ R` maximal, and `i : Z ⟶ X` a closed
immersion whose ideal sheaf is `𝔪 𝒪_X` (the fibre over the closed point `𝔪`). Then for every `n`
the defining ideal sheaf of `Zₙ ⟶ Zₙ₊₁` in the tower of infinitesimal neighbourhoods of `i` is a
finite biproduct of copies of `𝒪_{Z₀}`: this combines the sheaf-level trivialization
(`towerLayerFreeIso`, Unit 20) with the flatness algebra (Units 21, 22).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
universe u
namespace FanoThreefolds.PanelF.Claude20261208

open Stacks.Thickenings (globalRestrict nthOrderSucc nthOrderBottom
  nthOrderInfinitesimalNeighbourhood idealModuleSheaf)
open Stacks.Cohomology.FormalFunctions (baseIdealSheaf baseIdeal baseIdealSheaf_ideal)

noncomputable local instance hasFiniteBiproducts_schemeModules₂₃ {X : Scheme.{u}} :
    HasFiniteBiproducts (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

section Coborder

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem coborderRange_eq_top_of_isClosedImmersion : i.coborderRange = ⊤ := by
  apply SetLike.coe_injective
  change coborder (Set.range i) = Set.univ
  exact i.isClosedEmbedding.isClosed_range.coborder_eq

instance isIso_coborderRange_ι_of_isClosedImmersion : IsIso i.coborderRange.ι :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
    rw [Scheme.Opens.opensRange_ι]
    exact coborderRange_eq_top_of_isClosedImmersion i)

theorem ker_liftCoborder_eq_comap :
    i.liftCoborder.ker = i.ker.comap i.coborderRange.ι := by
  have h : IsPullback i.liftCoborder (𝟙 Z) i.coborderRange.ι i :=
    IsPullback.of_vert_isIso ⟨by simp [Scheme.Hom.liftCoborder_ι]⟩
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i, ← h.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

end Coborder

section Base

variable {R : Type u} [CommRing R] (𝔪 : Ideal R)

/-- The ring map `R ⟶ Γ(T, V)` induced by `g : T ⟶ Spec R`. -/
noncomputable def baseToSection {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) (V : T.Opens) :
    R →+* Γ(T, V) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop ≫ T.presheaf.map (homOfLE (le_top (a := V))).op).hom

theorem baseIdealSheaf_ideal_eq {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) (V : T.affineOpens) :
    (baseIdealSheaf R 𝔪 g).ideal V = Ideal.map (baseToSection g V.1) 𝔪 := by
  rw [baseIdealSheaf_ideal, baseIdeal, Ideal.map_map]
  rfl

theorem baseToSection_flat {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) [Flat g]
    (V : T.affineOpens) : (baseToSection g V.1).Flat := by
  have h1 : (g.appLE ⊤ V.1 le_top).hom.Flat :=
    Flat.flat_appLE g (isAffineOpen_top (Spec (.of R))) V.2 le_top
  have h2 : ((Scheme.ΓSpecIso (.of R)).inv).hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact RingHom.Flat.comp h2 h1

end Base

variable {R : Type u} [CommRing R] (𝔪 : Ideal R)

/-- **Free layers for a fibre of a flat family over a Noetherian affine base.** -/
theorem exists_towerLayerFreeIso [IsNoetherianRing R] [𝔪.IsMaximal]
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (g : X ⟶ Spec (.of R)) [Flat g]
    (hker : i.ker = baseIdealSheaf R 𝔪 g) (n : ℕ) :
    ∃ N : ℕ, Nonempty (idealModuleSheaf (nthOrderSucc i n) ≅
      ⨁ fun _ : Fin N => (modulePushforward (nthOrderBottom i n).toLRSHom.toShHom).obj
        (SheafOfModules.unit
          (structureSheafRing (nthOrderInfinitesimalNeighbourhood i 0).toSheafedSpace))) := by
  obtain ⟨N, b, hb, hA₀, hB₀⟩ := exists_pow_basis_family 𝔪 n (IsNoetherian.noetherian _)
  let g' : i.coborderRange.toScheme ⟶ Spec (.of R) := i.coborderRange.ι ≫ g
  have hK : i.liftCoborder.ker = baseIdealSheaf R 𝔪 g' := by
    rw [ker_liftCoborder_eq_comap, hker, Stacks.PuncturedSpectrumPicard.baseIdealSheaf_comap]
  have hKV : ∀ V : i.coborderRange.toScheme.affineOpens,
      i.liftCoborder.ker.ideal V = Ideal.map (baseToSection g' V.1) 𝔪 := fun V => by
    rw [hK, baseIdealSheaf_ideal_eq]
  refine ⟨N, ⟨towerLayerFreeIso i n
    (fun j => ((Scheme.ΓSpecIso (.of R)).inv ≫ g'.appTop).hom (b j)) (fun V => ?_)
    (fun V r => ?_)⟩⟩
  · letI := (baseToSection g' V.1).toAlgebra
    rw [hKV V]
    exact flat_basis_span 𝔪 n b hA₀
  · letI := (baseToSection g' V.1).toAlgebra
    haveI : Module.Flat R Γ(i.coborderRange.toScheme, V.1) := baseToSection_flat g' V
    rw [hKV V]
    exact flat_basis_relation 𝔪 n b hb hB₀ r

end FanoThreefolds.PanelF.Claude20261208
