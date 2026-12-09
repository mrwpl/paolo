import FanoThreefolds.ClaudeDeformationInvariantsUnit29
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.IdealPowerTowerSystem
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FreeNeighbourhood
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Restriction
import StacksFrontier.RingTheory.Module.Free.OfAdicQuotients

/-!
# Unit 30: algebraization of a compatible tower of finite locally free modules (complete base)

Let `A` be Noetherian and `I`-adically complete, `g : X ⟶ Spec A` proper with `X` locally
Noetherian, `J = I 𝒪_X`, and `(ℒₙ)` a compatible family of finite locally free modules on the
closed subschemes `V(J^{n+1})` (`Stacks.Coherent.IdealPowerStageModules J`). Then there is an open
`W ⊇ V(J)` and a finite locally free module `𝒢` on `W` restricting to `ℒ₀` on `V(J)`:

1. the `ℒₙ` form a coherent adic system;
2. by Grothendieck existence (Unit29) it is the completion of a coherent `𝒢` on `X`;
3. at a point of `V(J)` the stalk `𝒢_y` has free adic truncations, hence is free
   (`Stacks.FreeOfAdicQuotients`), so `𝒢` is finite locally free near `V(J)` (Stacks 0B8J);
4. `𝒢|_{V(J)} ≅ ℒ₀` (zeroth term of the completion, full faithfulness of closed pushforward).

This is the module half of step E2 of HANDOFF.md (the Picard wrapper is Unit31).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace FanoThreefolds.PanelF.Claude20261208

open Stacks.Cohomology.FormalFunctions (baseIdealSheaf)

/-- A coherent module free at every point of a set is finite locally free on an open
neighbourhood of that set (copy of the Stacks bookkeeping, with light imports). -/
theorem exists_isFiniteLocallyFree_restrict_of_free_stalks₃₀ {X : Scheme.{u}}
    [IsLocallyNoetherian X] (M : X.Modules) (hM : _root_.SheafOfModules.IsCoherent.{u} M)
    (T : Set X)
    (hfree : ∀ x ∈ T, Module.Free (X.presheaf.stalk x)
      ((Stacks.ModuleSkyscraper.modulesStalkFunctor X x).obj M)) :
    ∃ W : X.Opens, T ⊆ (W : Set X) ∧ Scheme.Modules.IsFiniteLocallyFree (M.restrict W.ι) := by
  classical
  choose W hmemW r hfreeW using fun x : T =>
    Scheme.Modules.exists_free_restrict_of_free_stalk M hM x.1 (hfree x.1 x.2)
  have key : ∀ Wsup : X.Opens, (∀ z : Wsup.toScheme, ∃ x : T, z.1 ∈ W x) →
      Scheme.Modules.IsFiniteLocallyFree (M.restrict Wsup.ι) := by
    intro Wsup hcov z
    obtain ⟨x, hx⟩ := hcov z
    refine ⟨Wsup.ι ⁻¹ᵁ W x, hx, ULift.{u} (Fin (r x)), inferInstance, ⟨?_⟩⟩
    exact ((Scheme.Modules.restrictFunctorComp (Wsup.ι ⁻¹ᵁ W x).ι Wsup.ι).app M).symm ≪≫
      ((Scheme.Modules.restrictFunctorCongr (morphismRestrict_ι Wsup.ι (W x))).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorComp (Wsup.ι ∣_ W x) (W x).ι).app M ≪≫
      (Scheme.Modules.restrictFunctor (Wsup.ι ∣_ W x)).mapIso (hfreeW x).some ≪≫
      (Scheme.Modules.restrictFreeIso (Wsup.ι ∣_ W x) _).symm
  exact ⟨⨆ x : T, W x, fun t ht => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨t, ht⟩, hmemW ⟨t, ht⟩⟩,
    key _ fun z => TopologicalSpace.Opens.mem_iSup.mp z.2⟩

/-- **Algebraization of a compatible tower of finite locally free modules over a complete
Noetherian base, near the bottom stage.** -/
theorem exists_isFiniteLocallyFree_of_idealPowerStageModules
    (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of A)) [IsProper g] [IsLocallyNoetherian X]
    (L : Stacks.Coherent.IdealPowerStageModules (baseIdealSheaf A I g))
    (hfreeL : ∀ n, Scheme.Modules.IsFiniteLocallyFree (L.obj n)) :
    ∃ (W : X.Opens) (j : ((baseIdealSheaf A I g) ^ (0 + 1)).subscheme ⟶ W.toScheme)
      (G : W.toScheme.Modules),
      j ≫ W.ι = ((baseIdealSheaf A I g) ^ (0 + 1)).subschemeι ∧
      Scheme.Modules.IsFiniteLocallyFree G ∧
      Nonempty ((Scheme.Modules.pullback j).obj G ≅ L.obj 0) := by
  classical
  obtain ⟨F, ⟨e⟩⟩ := exists_completion_iso_of_isProper A I g L.adicSystem
  let e' : ((Stacks.Algebraization.completionFunctor X (baseIdealSheaf A I g)).obj F).obj ≅
      L.adicSystem.obj :=
    (ObjectProperty.ι _).mapIso e
  have hFcoh : _root_.SheafOfModules.IsCoherent.{u} F.obj := F.property
  have : F.obj.IsQuasicoherent := isQuasicoherent_of_isCoherent _
  -- the bottom stage and its image
  let j0 := ((baseIdealSheaf A I g) ^ (0 + 1)).subschemeι
  let T : Set X := Set.range j0.base
  have hTsupp : ∀ x ∈ T, x ∈ (baseIdealSheaf A I g).support := by
    intro x hx
    have h1 : x ∈ (((baseIdealSheaf A I g) ^ (0 + 1)).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact hx
    rwa [zero_add, pow_one] at h1
  -- free stalks along the bottom stage
  have hfree : ∀ x ∈ T, Module.Free (X.presheaf.stalk x)
      ((Stacks.ModuleSkyscraper.modulesStalkFunctor X x).obj F.obj) := by
    intro x hx
    have hxs : AlgebraicGeometry.IdealSheafData.stalk (baseIdealSheaf A I g) x ≠ ⊤ := fun h =>
      ((AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_notMem_support _ x).mp h)
        (hTsupp x hx)
    have : Module.Finite (X.presheaf.stalk x)
        ((Stacks.ModuleSkyscraper.modulesStalkFunctor X x).obj F.obj) :=
      Stacks.Algebraization.finite_modulesStalk_of_isCoherent F.obj x
    refine Stacks.FreeOfAdicQuotients.free_of_forall_free_quotient_pow_smul_top hxs fun n => ?_
    obtain ⟨r, ⟨ψ⟩⟩ := L.exists_stalk_linearEquiv_pi hfreeL n x
    let φ := (Stacks.Algebraization.idealPowerQuotientStalkLinearEquiv (baseIdealSheaf A I g)
        (n + 1) F.obj x).trans
      (((Stacks.ModuleSkyscraper.modulesStalkFunctor X x).mapIso
        (eqToIso (Stacks.Algebraization.completionFunctor_obj X _ F n).symm ≪≫
          e'.app (op n))).toLinearEquiv.trans ψ)
    exact Module.Free.of_equiv
      (φ.extendScalarsOfSurjective Ideal.Quotient.mk_surjective).symm
  obtain ⟨W, hTW, hWflf⟩ :=
    exists_isFiniteLocallyFree_restrict_of_free_stalks₃₀ F.obj F.property T hfree
  -- the restriction of `𝒢` to the bottom stage
  have hker : j0.ker = (baseIdealSheaf A I g) ^ (0 + 1) := Scheme.IdealSheafData.ker_subschemeι _
  have := Stacks.Algebraization.isIso_pullback_map_cokernel_π_of_ker (baseIdealSheaf A I g)
    (0 + 1) F.obj j0 hker
  let e0 : (Scheme.Modules.pullback j0).obj F.obj ≅ L.obj 0 :=
    asIso ((Scheme.Modules.pullback j0).map (cokernel.π (C := X.Modules)
        (Stacks.Algebraization.idealPowerMultiple (baseIdealSheaf A I g) (0 + 1) F.obj).ι)) ≪≫
      (Scheme.Modules.pullback j0).mapIso
        (eqToIso (Stacks.Algebraization.completionFunctor_obj X _ F 0).symm ≪≫ e'.app (op 0)) ≪≫
      closedImmersionCounitIso j0 (L.obj 0)
  -- factor through `W`
  have hrange : Set.range j0.base ⊆ Set.range W.ι.base := by
    rw [Scheme.Opens.range_ι]; exact hTW
  let j' := IsOpenImmersion.lift W.ι j0 hrange
  have hj' : j' ≫ W.ι = j0 := IsOpenImmersion.lift_fac _ _ _
  let G : W.toScheme.Modules := (Scheme.Modules.pullback W.ι).obj F.obj
  have hG : Scheme.Modules.IsFiniteLocallyFree G :=
    Scheme.Modules.IsFiniteLocallyFree.of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app F.obj) hWflf
  exact ⟨W, j', G, hj', hG, ⟨(Scheme.Modules.pullbackComp j' W.ι).app F.obj ≪≫
      (Scheme.Modules.pullbackCongr hj').app F.obj ≪≫ e0⟩⟩

end FanoThreefolds.PanelF.Claude20261208
