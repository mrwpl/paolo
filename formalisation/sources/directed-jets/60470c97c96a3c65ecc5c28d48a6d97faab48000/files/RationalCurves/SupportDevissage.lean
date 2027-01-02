import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.CoherentDevissageSupportSubset
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.PointClosurePushforwardUnitStalk

/-! Coherent dévissage adapted from frenzymath/MiyaokaMori-CharZero,
19bb10861c147ef393d002cdb03489130b653880, Apache-2.0,
AlgebraicGeometry/Modules/Coherent/CoherentDevissageSupportSubset.lean.
For asymptotic higher cohomology we cannot infer the kernel case.
Instead take all coherent subobjects of the pushforward of the
structure sheaf of each integral closed subscheme as generators.
In particular the image of the first arrow of the generic span is
already such a generator, without any assertion on its quotient. -/

namespace RationalCurves.Positivity
set_option autoImplicit false
set_option maxHeartbeats 900000

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section

open MiyaokaMori.CoherentDevissage in
theorem devissage
    {X : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] (T : Set X)
    (P : X.Modules → Prop)
    (hzero : ∀ F : X.Modules, F.IsCoherent → CategoryTheory.Limits.IsZero F → P F)
    (h23 : ∀ S : CategoryTheory.ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
      S.X₁.support ⊆ T → S.X₂.support ⊆ T → S.X₃.support ⊆ T →
      (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₁ → P S.X₃ → P S.X₂))
    (hgen : ∀ ξ ∈ T, ∀ G : X.Modules, G.IsCoherent →
      ∀ j : G ⟶ AlgebraicGeometry.Scheme.Modules.pointClosureUnitPushforward ξ, Mono j → P G)
    (F : X.Modules) [F.IsCoherent] (hF : F.support ⊆ T) : P F := by
  classical
  have hcl : ∀ (H : X.Modules) [H.IsCoherent], IsClosed H.support :=
    fun H _ => isClosed_support_of_isCoherent H
  -- extension and quotient steps
  have h23' : ∀ (S : ShortComplex X.Modules), S.ShortExact →
      (S.X₁.IsCoherent ∧ S.X₂.IsCoherent ∧ S.X₃.IsCoherent) →
      (S.X₁.support ⊆ T ∧ S.X₂.support ⊆ T ∧ S.X₃.support ⊆ T) →
      (P S.X₁ → P S.X₂ → P S.X₃) ∧ (P S.X₁ → P S.X₃ → P S.X₂) :=
    fun S hS hc hs => h23 S hS hc.1 hc.2.1 hc.2.2 hs.1 hs.2.1 hs.2.2
  have hsuppT : ∀ {A B C : X.Modules} {W : Set X}, (A.support ⊆ W ∧ B.support ⊆ W ∧ C.support ⊆ W) →
      W ⊆ T → (A.support ⊆ T ∧ B.support ⊆ T ∧ C.support ⊆ T) :=
    fun h hW => ⟨h.1.trans hW, h.2.1.trans hW, h.2.2.trans hW⟩
  -- `P` is invariant under isomorphisms of coherent sheaves supported in `T`
  have hiso : ∀ {A B : X.Modules} (e : A ≅ B), A.IsCoherent → A.support ⊆ T → P A → P B := by
    intro A B e hA hAT hPA
    have := hA
    have hB : B.IsCoherent := isCoherent_of_iso e
    have hC : (cokernel e.hom).IsCoherent := isCoherent_cokernel e.hom
    have hCz : IsZero (cokernel e.hom) := isZero_cokernel_of_epi e.hom
    have hCsupp : (cokernel e.hom).support ⊆ T := by
      rw [support_eq_empty_of_isZero hCz]; exact Set.empty_subset _
    have hBsupp : B.support ⊆ T := (support_eq_of_iso e).symm ▸ hAT
    exact (h23' (ShortComplex.cokernelSequence e.hom) (cokernelSequence_shortExact e.hom)
      ⟨hA, hB, hC⟩ ⟨hAT, hBsupp, hCsupp⟩).2 hPA (hzero _ hC hCz)
  -- Noetherian induction on the closed support
  suffices key : ∀ Z : Closeds X, ∀ (H : X.Modules), H.IsCoherent → H.support ⊆ (Z : Set X) →
      H.support ⊆ T → P H from key ⟨F.support, hcl F⟩ F inferInstance le_rfl hF
  intro Z
  refine WellFounded.induction (C := fun Z : Closeds X => ∀ (H : X.Modules), H.IsCoherent →
    H.support ⊆ (Z : Set X) → H.support ⊆ T → P H) (wellFounded_lt (α := Closeds X)) Z ?_
  clear Z
  intro Z IH F' hF'coh hF'Z hF'T
  have := hF'coh
  -- sheaves whose support misses a point of `Z` have support strictly inside `Z`
  have outer : ∀ (H : X.Modules), H.IsCoherent → H.support ⊆ (Z : Set X) → H.support ⊆ T →
      (∃ ξ ∈ (Z : Set X), ξ ∉ H.support) → P H := by
    intro H hH hHZ hHT hξ
    obtain ⟨ξ, hξZ, hξH⟩ := hξ
    have := hH
    have hle : (⟨H.support, hcl H⟩ : Closeds X) ≤ Z := hHZ
    have hne : (⟨H.support, hcl H⟩ : Closeds X) ≠ Z := by
      intro heq
      apply hξH
      have : H.support = (Z : Set X) := congrArg SetLike.coe heq
      rw [this]; exact hξZ
    exact IH _ (lt_of_le_of_ne hle hne) H hH le_rfl hHT
  by_cases hZF : F'.support = (Z : Set X)
  swap
  · obtain ⟨ξ, hξZ, hξF⟩ : ∃ ξ ∈ (Z : Set X), ξ ∉ F'.support := by
      by_contra hcon
      push Not at hcon
      exact hZF (Set.Subset.antisymm hF'Z hcon)
    exact outer F' hF'coh hF'Z hF'T ⟨ξ, hξZ, hξF⟩
  rcases (Z : Set X).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · exact hzero F' hF'coh (isZero_of_support_eq_empty F' (hZF.trans hemp))
  -- a generic point `ξ` of `Z = Supp F'`
  have hxF : x ∈ F'.support := by rw [hZF]; exact hx
  obtain ⟨ξ, hξgen, -⟩ := exists_mem_genericPoints_specializes F' hxF
  have hξZ : ξ ∈ (Z : Set X) := by rw [← hZF]; exact hξgen.1
  have hξmin : ∀ η ∈ (Z : Set X), η ⤳ ξ → η = ξ := by
    intro η hη hs
    rw [← hZF] at hη
    exact hξgen.2 η hη hs
  -- inner induction on the length of the stalk at `ξ`
  have inner : ∀ n : ℕ, ∀ (H : X.Modules), H.IsCoherent → H.support ⊆ (Z : Set X) → H.support ⊆ T →
      Module.length (X.presheaf.stalk ξ) (H.stalk ξ) ≤ n → P H := by
    intro n
    induction n with
    | zero =>
      intro H hH hHZ hHT hlen
      have hlen0 : Module.length (X.presheaf.stalk ξ) (H.stalk ξ) = 0 :=
        le_antisymm (by exact_mod_cast hlen) bot_le
      have hsub : Subsingleton (H.stalk ξ) := Module.length_eq_zero_iff.mp hlen0
      exact outer H hH hHZ hHT ⟨ξ, hξZ, not_nontrivial_iff_subsingleton.mpr hsub⟩
    | succ n ihn =>
      intro H hH hHZ hHT hlen
      have := hH
      by_cases hξH : ξ ∈ H.support
      swap
      · exact outer H hH hHZ hHT ⟨ξ, hξZ, hξH⟩
      -- the generator at `ξ` and the injective map `G_ξ → H_ξ`
      let G := AlgebraicGeometry.Scheme.Modules.pointClosureUnitPushforward ξ
      have : G.IsCoherent :=
        AlgebraicGeometry.Scheme.Modules.pointClosureUnitPushforward_isCoherent ξ
      have hGsupp : G.support = closure {ξ} :=
        AlgebraicGeometry.Scheme.Modules.pointClosureUnitPushforward_support ξ
      have hGlen : Module.length (X.presheaf.stalk ξ) (G.stalk ξ) = 1 :=
        (AlgebraicGeometry.Scheme.Modules.pushforward_unit_pointClosure_stalk ξ).2
      have hHnt : Nontrivial (H.stalk ξ) := hξH
      have hHfin : Module.length (X.presheaf.stalk ξ) (H.stalk ξ) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hlen
      obtain ⟨f, hfinj⟩ := exists_injective_linearMap_of_length_eq_one hGlen hHfin
      obtain ⟨G', ι, ψ, hG'coh, hG'supp, hιbij, hψι⟩ :=
        AlgebraicGeometry.Scheme.Modules.exists_coherent_hom_of_stalk_linearMap G H ξ f
      have := hG'coh
      -- supports: everything lives inside `Supp H ⊆ Z ∩ T`
      have hclosure : closure {ξ} ⊆ H.support :=
        (hcl H).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξH)
      have hGH : G.support ⊆ H.support := by rw [hGsupp]; exact hclosure
      have hG'H : G'.support ⊆ H.support := hG'supp.trans (Set.union_subset hGH le_rfl)
      have hHZT : H.support ⊆ (Z : Set X) ∩ T := Set.subset_inter hHZ hHT
      -- stalk maps at `ξ`
      have hψinj : Function.Injective ((AlgebraicGeometry.Scheme.Modules.stalkFunctor ξ).map ψ).hom := by
        intro a b hab
        apply hιbij.1
        apply hfinj
        exact (hψι a).symm.trans (hab.trans (hψι b))
      -- Step 1: `P` for the sheaves with zero stalk at `ξ`
      have hPkerι : P (kernel ι) :=
        outer _ (isCoherent_kernel ι) ((support_subset_of_mono (kernel.ι ι)).trans (hG'H.trans hHZ))
          ((support_subset_of_mono (kernel.ι ι)).trans (hG'H.trans hHT))
          ⟨ξ, hξZ, notMem_support_kernel_of_injective ι ξ hιbij.1⟩
      have hPkerψ : P (kernel ψ) :=
        outer _ (isCoherent_kernel ψ) ((support_subset_of_mono (kernel.ι ψ)).trans (hG'H.trans hHZ))
          ((support_subset_of_mono (kernel.ι ψ)).trans (hG'H.trans hHT))
          ⟨ξ, hξZ, notMem_support_kernel_of_injective ψ ξ hψinj⟩
      -- Step 2: `P G'`
      have hPimι : P (Abelian.image ι) :=
        hgen ξ (hHT hξH) _ (isCoherent_image ι) (Abelian.image.ι ι) inferInstance
      have hPcoimι : P (Abelian.coimage ι) :=
        hiso (Abelian.coimageIsoImage ι).symm (isCoherent_image ι)
          ((support_subset_of_mono (kernel.ι (cokernel.π ι))).trans (hGH.trans hHT)) hPimι
      have hPG' : P G' :=
        (h23' _ (coimageSequence_shortExact ι) (coimageSequence_isCoherent ι)
          (hsuppT (coimageSequence_support ι) (hG'H.trans hHT))).2 hPkerι hPcoimι
      -- Step 3: `P (im ψ)`
      have hPcoimψ : P (Abelian.coimage ψ) :=
        (h23' _ (coimageSequence_shortExact ψ) (coimageSequence_isCoherent ψ)
          (hsuppT (coimageSequence_support ψ) (hG'H.trans hHT))).1 hPkerψ hPG'
      have hPimψ : P (Abelian.image ψ) :=
        hiso (Abelian.coimageIsoImage ψ) (isCoherent_coimage ψ)
          ((support_subset_of_epi (cokernel.π (kernel.ι ψ))).trans (hG'H.trans hHT)) hPcoimψ
      -- Step 4: lengths at `ξ`
      have hlenG' : Module.length (X.presheaf.stalk ξ) (G'.stalk ξ) = 1 :=
        (length_stalk_eq_of_bijective ι ξ hιbij).trans hGlen
      have hlenkerψ : Module.length (X.presheaf.stalk ξ) ((kernel ψ).stalk ξ) = 0 :=
        Module.length_eq_zero_iff.mpr (subsingleton_stalk_kernel_of_injective ψ ξ hψinj)
      have h1 := length_stalk_add_of_shortExact _ (coimageSequence_shortExact ψ) ξ
      have hlencoim : Module.length (X.presheaf.stalk ξ) ((Abelian.coimage ψ).stalk ξ) = 1 := by
        have h1' : Module.length (X.presheaf.stalk ξ) (G'.stalk ξ) =
            Module.length (X.presheaf.stalk ξ) ((kernel ψ).stalk ξ) +
              Module.length (X.presheaf.stalk ξ) ((Abelian.coimage ψ).stalk ξ) := h1
        rw [hlenG', hlenkerψ, zero_add] at h1'
        exact h1'.symm
      have hlenim : Module.length (X.presheaf.stalk ξ) ((Abelian.image ψ).stalk ξ) = 1 :=
        (length_stalk_eq_of_iso (Abelian.coimageIsoImage ψ) ξ).symm.trans hlencoim
      have h2 := length_stalk_add_of_shortExact _ (imageSequence_shortExact ψ) ξ
      have hlencok : Module.length (X.presheaf.stalk ξ) ((cokernel ψ).stalk ξ) ≤ n := by
        have h2' : Module.length (X.presheaf.stalk ξ) (H.stalk ξ) =
            Module.length (X.presheaf.stalk ξ) ((Abelian.image ψ).stalk ξ) +
              Module.length (X.presheaf.stalk ξ) ((cokernel ψ).stalk ξ) := h2
        rw [h2', hlenim] at hlen
        have hcast : ((n + 1 : ℕ) : ℕ∞) = 1 + (n : ℕ∞) := by
          push_cast
          ring
        rw [hcast] at hlen
        exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp hlen
      have hPcokψ : P (cokernel ψ) :=
        ihn _ (isCoherent_cokernel ψ) ((support_subset_of_epi (cokernel.π ψ)).trans hHZ)
          ((support_subset_of_epi (cokernel.π ψ)).trans hHT) hlencok
      -- Step 5: `P H`
      exact (h23' _ (imageSequence_shortExact ψ) (imageSequence_isCoherent ψ)
        (hsuppT (imageSequence_support ψ) hHT)).2 hPimψ hPcokψ
  -- finite length of `F'_ξ`
  have hfin : Module.length (X.presheaf.stalk ξ) (F'.stalk ξ) ≠ ⊤ :=
    AlgebraicGeometry.Scheme.Modules.length_stalk_ne_top_of_forall_specializes F' ξ
      (fun η hs hη => hξgen.2 η hη hs)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  exact inner n F' hF'coh hF'Z hF'T hn.symm.le

end

end RationalCurves.Positivity
