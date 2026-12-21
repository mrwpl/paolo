import FanoThreefolds.ClaudeDeformationInvariantsUnit32

/-!
# Unit 38: over a complete local base, fibre classes extend to the whole total space

Unit 32 extends a Picard class of the closed fibre to an open subscheme `V` containing the
closed fibre.  If `g` is proper and the base is the spectrum of a complete local ring, `V` is
everything: the image of the closed complement of `V` is closed in `Spec A`, hence contains the
closed point if nonempty, but the closed fibre lies in `V`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208

open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClass_comp)
open Stacks.Thickenings (nthOrderToBase nthOrderInfinitesimalNeighbourhood nthOrderInclusion
  nthOrderInclusion_toBase)

instance isClosedImmersion_specQuotient₃₈ (A : Type u) [CommRing A] (I : Ideal A) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  IsClosedImmersion.spec_of_quotient_mk (R := .of A) I

/-- An open subscheme of a proper scheme over a complete local ring which contains the closed
fibre is everything. -/
theorem surjective_of_contains_closedFibre₃₈ {Y V : Scheme.{u}} {A : Type u} [CommRing A]
    (𝔪 : Ideal A) [𝔪.IsMaximal] [IsAdicComplete 𝔪 A] (g : Y ⟶ Spec (.of A)) [IsProper g]
    (ι : V ⟶ Y) [IsOpenImmersion ι]
    (h : ∀ y : Y, (g.base y).asIdeal = 𝔪 → y ∈ Set.range ι.base) :
    Function.Surjective ι.base := by
  have := isLocalRing_of_isAdicComplete_maximal 𝔪
  intro y
  by_contra hy
  have hF : IsClosed (Set.range ι.base)ᶜ := ι.isOpenEmbedding.isOpen_range.isClosed_compl
  have hG : IsClosed (g.base '' (Set.range ι.base)ᶜ) := g.isClosedMap _ hF
  let P : PrimeSpectrum A := ⟨𝔪, inferInstance⟩
  have hI : (g.base y).asIdeal ≤ 𝔪 := by
    rw [IsLocalRing.eq_maximalIdeal ‹𝔪.IsMaximal›]
    exact IsLocalRing.le_maximalIdeal (g.base y).isPrime.ne_top
  have hsp : @Specializes (PrimeSpectrum A) _ (g.base y) P :=
    (PrimeSpectrum.le_iff_specializes (R := A) (g.base y) P).1 hI
  obtain ⟨y', hy', hgy'⟩ := Specializes.mem_closed (X := Spec (.of A)) hsp hG ⟨y, hy, rfl⟩
  exact hy' (h y' (by rw [hgy']))

/-- **Extension of Picard classes off the closed fibre, over a complete local base, to the whole
total space.** -/
theorem exists_picardClass_extension_of_complete₃₈ {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] {A : Type u} [CommRing A] [IsNoetherianRing A] (𝔪 : Ideal A)
    [𝔪.IsMaximal] [IsAdicComplete 𝔪 A] (g : Y ⟶ Spec (.of A)) [Flat g] [IsProper g]
    [IsLocallyNoetherian Y] (hker : i.ker = baseIdealSheaf A 𝔪 g)
    (hrange : ∀ y : Y, (g.base y).asIdeal = 𝔪 → y ∈ Set.range i.base)
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf
        (Stacks.Thickenings.nthOrderInfinitesimalNeighbourhood i 0).ringCatSheaf).obj
          (Stacks.PuncturedSpectrumPicard.bottomStructureSheaf i)) 2, y = 0)
    (c₀ : ofScheme (nthOrderInfinitesimalNeighbourhood i 0)) :
    ∃ c : ofScheme Y, schemePullbackClass (nthOrderToBase i 0) c = c₀ := by
  obtain ⟨V, ι, hι, j, cV, hj, hcV⟩ :=
    exists_open_picardClass_extension_of_complete i 𝔪 g hker h0 c₀
  have := hι
  have hsurj : Function.Surjective ι.base := by
    refine surjective_of_contains_closedFibre₃₈ 𝔪 g ι (fun y hy => ?_)
    obtain ⟨z, rfl⟩ := hrange y hy
    refine ⟨j.base ((nthOrderInclusion i 0).base z), ?_⟩
    have hc : (nthOrderInclusion i 0 ≫ j) ≫ ι = i := by
      rw [Category.assoc, hj, nthOrderInclusion_toBase]
    have := congrArg (fun h : Z ⟶ Y => h.base z) hc
    simpa [Scheme.Hom.comp_apply] using this
  have : Surjective ι := ⟨hsurj⟩
  have : IsIso ι := (isIso_iff_isOpenImmersion_and_surjective ι).2 ⟨inferInstance, inferInstance⟩
  refine ⟨schemePullbackClass (inv ι) cV, ?_⟩
  rw [schemePullbackClass_comp, (IsIso.comp_inv_eq ι).2 hj.symm]
  exact hcV

/-- The closed fibre `Y ×_{Spec A} Spec(A/𝔪)` meets every point over the closed point. -/
theorem mem_range_closedFibre₃₈ {Y : Scheme.{u}} {A : Type u} [CommRing A] (𝔪 : Ideal A)
    [𝔪.IsMaximal] (g : Y ⟶ Spec (.of A)) (y : Y) (hy : (g.base y).asIdeal = 𝔪) :
    y ∈ Set.range (pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)))).base := by
  have hr := Scheme.Pullback.range_fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)))
  have hmem : y ∈ (g : Y → Spec (.of A)) ⁻¹'
      Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪))) := by
    let x : PrimeSpectrum (A ⧸ 𝔪) := ⟨⊥, inferInstance⟩
    refine ⟨(x : Spec (.of (A ⧸ 𝔪))), ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk 𝔪) ⊥ = (g.base y).asIdeal
    rw [hy, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [← hr] at hmem
  exact hmem

/-- **Extension to the whole total space, with the closed fibre as an explicit fibre product.** -/
theorem exists_picardClass_extension_closedFibre₃₈ {Y : Scheme.{u}} {A : Type u} [CommRing A]
    [IsNoetherianRing A] (𝔪 : Ideal A) [𝔪.IsMaximal] [IsAdicComplete 𝔪 A]
    (g : Y ⟶ Spec (.of A)) [Flat g] [IsProper g] [IsLocallyNoetherian Y]
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf
        (Stacks.Thickenings.nthOrderInfinitesimalNeighbourhood
          (pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)))) 0).ringCatSheaf).obj
          (Stacks.PuncturedSpectrumPicard.bottomStructureSheaf
            (pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)))))) 2, y = 0)
    (c₀ : ofScheme (nthOrderInfinitesimalNeighbourhood
      (pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)))) 0)) :
    ∃ c : ofScheme Y, schemePullbackClass (nthOrderToBase
      (pullback.fst g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)))) 0) c = c₀ :=
  exists_picardClass_extension_of_complete₃₈ _ 𝔪 g
    (Stacks.PuncturedSpectrumPicard.baseIdealSheaf_eq_ker_pullback_fst A 𝔪 g).symm
    (fun y hy => mem_range_closedFibre₃₈ 𝔪 g y hy) h0 c₀

end FanoThreefolds.PanelF.Claude20261208
