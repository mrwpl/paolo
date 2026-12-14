import FanoThreefolds.PanelEResidualRegularFirstMember
import FanoThreefolds.PanelEResidualClosedPoints
import FanoThreefolds.PanelEResidualFreeLocus
import FanoThreefolds.PanelESectionPairSmooth

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace IsLocalRing
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.ImmersionEvaluationSurjective (baseGerm)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open MMP.Threefold.Bridges (systemSection systemSection_apply coefficientSpace coefficientPoint)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private noncomputable def finiteBaseJet {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (H : X.Modules) (x : X) (f : PairAffineFrame H x) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm (X ↘ Spec (.of k)) x).toAlgebra
    Γ(H,⊤) →ₗ[k] X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x)^2 := by
  let p := X ↘ Spec (.of k)
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm p x).toAlgebra
  let g := globalPairJetLinear p H x f
  refine { toFun := fun a => g a, map_add' := fun a b => g.map_add a b, map_smul' := fun c a => ?_ }
  refine Eq.trans ?_ (g.map_smul c a)
  apply congrArg (fun z : globalSectionsOverField k p H => g z)
  change (Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.baseRingHom k X c) • a =
    ((((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom c) : Γ(X,⊤)) • a
  rw [appLE_top_top_eq_appTop] <;> rfl

/-- For a complete system with finite base, separate pointwise first-jet
witnesses suffice to choose one nonzero section with an everywhere regular
original zero scheme. Bertini is applied only on the open where the restricted
system generates. -/
theorem exists_regularMember_of_finiteBase_and_pointwiseJets
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsVariety k (X ↘ Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] {n : ℕ}
    (v : Module.Basis (Fin (n+1)) k Γ(H,⊤)) :
    let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
    (U : Set X)ᶜ.Finite → (∀ x : X, x ∉ U → ∃ a : Γ(H,⊤),
      ¬ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X H a) x ≤ maximalIdeal (X.presheaf.stalk x)^2) →
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧ IsRegular (zeroScheme X H (t.eval (op ⊤))).subscheme := by
  classical
  intro U finite jets
  let p := X ↘ Spec (.of k)
  let I := (U : Set X)ᶜ
  letI : Fintype I := finite.fintype
  letI : IsIntegral X := (inferInstance : IsVariety k p).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := {}
  have openNe : (U : Set X).Nonempty := ⟨genericPoint X,
    Opens.mem_iSup.mpr ⟨v 0,fixedGeneric_nonvanishing H _ (v.ne_zero 0)⟩⟩
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  letI : Nonempty U.toScheme := ⟨⟨_,openNe.choose_spec⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : IsVariety k (U.toScheme ↘ Spec (.of k)) :=
    (show IsVariety k (U.ι ≫ p) from { toIsIntegral := inferInstance })
  letI : Smooth (U.toScheme ↘ Spec (.of k)) := inferInstanceAs (Smooth (U.ι ≫ p))
  let L := (Scheme.Modules.pullback U.ι).obj H
  letI := isInvertible_pullbackObj U.ι H
  let b (i : Fin (n+1)) := pullbackGlobalSections U.ι H (v i)
  have onto : Function.Surjective (systemSection (k := k) (v : Fin (n+1) → Γ(H,⊤))) :=
    fun a => ⟨fun i => v.repr a i,(systemSection_apply _ _).trans (v.sum_repr a)⟩
  have free := residualBasis_generates_freeLocus H (v : Fin (n+1) → Γ(H,⊤)) onto
  let Y (_ : PEmpty.{u+1}) := U.toScheme
  let z (i : PEmpty.{u+1}) : Y i ⟶ U.toScheme := 𝟙 _
  letI : ∀ i, IsImmersion (z i) := fun i => i.elim
  letI : ∀ i, Smooth (z i ≫ U.toScheme ↘ Spec (.of k)) := fun i => i.elim
  obtain ⟨O,dense,good⟩ := (MMP.Threefold.Bridges.exists_dense_open_smooth_zeroScheme b free z).1
  letI : Nonempty (coefficientSpace k n) := ⟨coefficientPoint 0⟩
  obtain ⟨x,hx⟩ := dense.nonempty
  obtain ⟨_,⟨Q,rfl⟩,hxQ,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx O.isOpen
  have qne : Q ≠ 0 := fun eq => (PrimeSpectrum.mem_basicOpen Q x).mp hxQ (eq ▸ Ideal.zero_mem _)
  let A := systemSection (k := k) (v : Fin (n+1) → Γ(H,⊤))
  let J (x : I) : Submodule k (Fin (n+1) → k) := by
    letI : Algebra k (X.presheaf.stalk x.1) := (baseGerm p x.1).toAlgebra
    exact LinearMap.ker ((finiteBaseJet H x.1 (pairFrameAt H x.1)).comp A)
  have strict (x : I) : J x ≠ ⊤ := by
    letI : Algebra k (X.presheaf.stalk x.1) := (baseGerm p x.1).toAlgebra
    intro all
    obtain ⟨a,out⟩ := jets x x.2
    obtain ⟨c,hc⟩ := onto a
    have m : c ∈ J x := all ▸ Submodule.mem_top
    let fr := pairFrameAt H x.1
    have e : pairFrameJet H fr.chart fr.equiv x.1 fr.mem (A c) = 0 := LinearMap.mem_ker.mp m
    change A c = a at hc
    rw [hc] at e
    apply out
    rw [Stacks.Divisors.stalk_zeroScheme_eq_span_germ H a fr.chart fr.equiv _ rfl x.1 fr.mem]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.Quotient.eq_zero_iff_mem.mp e))
  have na : LinearMap.ker A ≠ ⊤ := by
    intro h
    obtain ⟨c,hc⟩ := onto (v 0)
    exact v.ne_zero 0 (hc ▸ LinearMap.mem_ker.mp (show c ∈ LinearMap.ker A from h ▸ Submodule.mem_top))
  let P : Option I → Submodule k (Fin (n+1) → k) := Option.elim' (LinearMap.ker A) J
  obtain ⟨c,take,miss⟩ := fixedReducedPair_coefficientAvoidance Q qne P (fun i => by cases i with
    | none => exact na
    | some x => exact strict x)
  have ne : A c ≠ 0 := fun h => miss none (LinearMap.mem_ker.mpr h)
  have accepts : coefficientPoint c ∈ O := sub (show Q ∉ RingHom.ker (MvPolynomial.eval c) from
    fun h => take (RingHom.mem_ker.mp h))
  let D := zeroScheme X H (A c)
  have cart := isEffectiveCartierDivisor_zeroScheme_of_ne_zero H _ ne
  let r := Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.pullbackSectionsₗ k U.ι H
    (rfl : U.ι ≫ p = U.toScheme ↘ Spec (.of k))
  have natural : pullbackGlobalSections U.ι H (A c) = systemSection b c := by
    change r (systemSection v c) = systemSection b c
    simp only [systemSection_apply,map_sum,map_smul] <;> rfl
  let D' := D.comap U.ι
  have eqn : D' = zeroScheme U.toScheme L (systemSection b c) :=
    (Stacks.Divisors.zeroScheme_pullback U.ι H _).symm.trans (congrArg (zeroScheme U.toScheme L) natural)
  have sm : Smooth (D'.subschemeι ≫ (U.toScheme ↘ Spec (.of k))) := by
    rw [eqn]; exact (good c accepts).1 inferInstance
  have regOpen := @isRegular_of_smooth_over_field k _ _ _ sm
  let e := D.comapIso U.ι
  let j := e.hom ≫ pullback.snd U.ι D.subschemeι
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (e.hom ≫ pullback.snd U.ι D.subschemeι))
  have rangej : Set.range j = D.subschemeι ⁻¹' Set.range U.ι :=
    (e.hom.surjective.range_comp (pullback.snd U.ι D.subschemeι)).trans (Scheme.Pullback.range_snd U.ι D.subschemeι)
  let t := Stacks.SheafOfModules.sectionsOfTop H (A c)
  refine ⟨t,(Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne ne,?_⟩
  rw [show t.eval (op ⊤) = A c from Stacks.SheafOfModules.sectionsOfTop_eval_top H _]
  apply (isRegular_iff_regular_stalks D.subscheme).2
  refine ⟨LocallyOfFiniteType.isLocallyNoetherian D.subschemeι, fun y => ?_⟩
  by_cases live : D.subschemeι y ∈ U
  · have hit : y ∈ Set.range j := by
      rw [rangej]
      exact ⟨⟨_,live⟩,rfl⟩
    obtain ⟨w,rfl⟩ := hit
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion j w).mp (regOpen.isRegularLocalRing_stalk w)
  · apply (cartierMember_regularStalk_iff_firstJet (isRegular_of_smooth_over_field p) D cart y).2
    let x : I := ⟨D.subschemeι y,live⟩
    letI : Algebra k (X.presheaf.stalk x.1) := (baseGerm p x.1).toAlgebra
    let fr := pairFrameAt H x.1
    intro low
    apply miss (some x)
    apply LinearMap.mem_ker.mpr
    change pairFrameJet H fr.chart fr.equiv x.1 fr.mem (A c) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply low
    rw [Stacks.Divisors.stalk_zeroScheme_eq_span_germ H (A c) fr.chart fr.equiv _ rfl x.1 fr.mem]
    exact Ideal.mem_span_singleton_self _

/-- If the complete anticanonical system fails to generate on an original
smooth prime Fano threefold, its base contains infinitely many points or it
has a point where every original section vanishes to second order. -/
theorem anticanonicalFailure_infiniteBase_or_allSecondOrder
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (d : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle s)
    letI inv : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 inv
    let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber s = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ L : X.picardGroup, X.picardClass H cls = m • L} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H,⊤) → Γ(H,⊤)) →
    (U : Set X)ᶜ.Infinite ∨ ∃ x : X, x ∉ U ∧ ∀ a : Γ(H,⊤),
      AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X H a) x ≤ maximalIdeal (X.presheaf.stalk x)^2 := by
  classical
  let H := sheafDual (canonicalBundle s)
  letI inv : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s d
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
  refine fun ample rho idx fail => ?_
  by_cases fin : (U : Set X)ᶜ.Finite
  · right
    by_contra bad
    apply fail
    apply anticanonicalGeneration_of_oneRegularFirstMember s d ample rho idx
    have vol := anticanonicalVolume_eq_twice_sections_sub_six s d H (Iso.refl H) ample
    have positive := selfIntersectionNumber_pos k s (𝟙 X) 3 d H ample
    have rank := residualRank_globalSections (k := k) H
    change Module.finrank k (globalSectionsOverField k s H) = Module.finrank k Γ(H,⊤) at rank
    rw [rank] at vol
    have many : 0 < Module.finrank k Γ(H,⊤) := by omega
    letI : Module.Finite k Γ(H,⊤) := Module.finite_of_finrank_pos many
    let n := Module.finrank k Γ(H,⊤) - 1
    let basis := Module.finBasisOfFinrankEq k Γ(H,⊤) (show Module.finrank k Γ(H,⊤) = n+1 by dsimp [n]; omega)
    letI : IsVariety k (X ↘ Spec (.of k)) := inferInstanceAs (IsVariety k s)
    letI : Smooth (X ↘ Spec (.of k)) := inferInstanceAs (Smooth s)
    apply exists_regularMember_of_finiteBase_and_pointwiseJets H basis fin
    intro x hx
    by_contra nope
    apply bad
    refine ⟨x,hx,fun a => ?_⟩
    by_contra out
    exact nope ⟨a,out⟩
  · exact Or.inl fin

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

/-- An infinite closed subset of a finite-dimensional Noetherian scheme contains
the support of a reduced integral closed curve on that very scheme. -/
theorem exists_integralClosedCurve_in_infiniteClosed {X : Scheme.{u}} [IsNoetherian X]
    {d : ℕ} (bound : topologicalKrullDim X ≤ d) {Z : Set X} (closed : IsClosed Z)
    (inf : Z.Infinite) : ∃ C : X.IdealSheafData, IsIntegral C.subscheme ∧
      topologicalKrullDim C.subscheme = 1 ∧ (C.support : Set X) ⊆ Z := by
  classical
  letI : QuasiSober Z := closed.isClosedEmbedding_subtypeVal.quasiSober
  have large : ∃ x ∈ Z, ¬ topologicalKrullDim (closure ({x} : Set X)) ≤ 0 := by
    by_contra! small
    have f := Stacks.Topology.Dimension.finite_of_topologicalKrullDim_le_zero
      (topologicalKrullDim_le_of_forall_closure closed small)
    apply inf
    simpa using f.image (Subtype.val : Z → X)
  obtain ⟨x,hx,hbig⟩ := large
  let V := IrreducibleCloseds.closureSingleton x
  have dimV : topologicalKrullDim (closure ({x} : Set X)) = (Order.height V : WithBot ℕ∞) :=
    topologicalKrullDim_coe_eq_height V
  have positive : (1 : ℕ∞) ≤ Order.height V := by
    rw [dimV] at hbig
    have h : (0 : ℕ∞) < Order.height V := WithBot.coe_lt_coe.mp (lt_of_not_ge hbig)
    exact Order.one_le_iff_pos.mpr h
  have finite : Order.height V < ⊤ := by
    have h : (Order.height V : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := (Order.height_le_krullDim V).trans bound
    have g : Order.height V ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp h
    exact g.trans_lt (ENat.natCast_lt_top d)
  obtain ⟨W,sub,hw⟩ : ∃ W : IrreducibleCloseds X, W ≤ V ∧ Order.height W = 1 := by
    rcases eq_or_lt_of_le positive with h|h
    · exact ⟨V,le_rfl,h.symm⟩
    · obtain ⟨W,less,rank⟩ := (Order.coe_lt_height_iff (n := 1) finite).mp h
      exact ⟨W,less.le,rank⟩
  let T : Closeds X := ⟨W,W.isClosed⟩
  let C := Scheme.IdealSheafData.vanishingIdeal T
  letI : IsReduced C.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  letI : IrreducibleSpace C.subscheme := Subtype.irreducibleSpace W.isIrreducible
  refine ⟨C,isIntegral_of_irreducibleSpace_of_isReduced _,?_,?_⟩
  · change topologicalKrullDim (W : Set X) = 1
    rw [topologicalKrullDim_coe_eq_height,hw]; rfl
  · rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact (SetLike.coe_subset_coe.mpr sub).trans (closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx))

/-- The square of the ideal of one original closed point is determined by the
square of its maximal ideal at that point. This identifies the global doubled
centre used for vanishing of all the original sections. -/
theorem le_pointIdealSquare_iff_stalk {X : Scheme.{u}} (D : X.IdealSheafData)
    {x : X} (closed : IsClosed ({x} : Set X)) :
    D ≤ (Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X))^2 ↔
      AlgebraicGeometry.IdealSheafData.stalk D x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x)^2 := by
  let P := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
  have here : AlgebraicGeometry.IdealSheafData.stalk P x = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    AlgebraicGeometry.IdealSheafData.stalk_vanishingIdeal_singleton x closed
  change D ≤ P^2 ↔ _
  constructor
  · intro h
    have m := AlgebraicGeometry.IdealSheafData.stalk_mono h x
    rwa [AlgebraicGeometry.IdealSheafData.stalk_pow,here] at m
  · intro h
    apply AlgebraicGeometry.IdealSheafData.le_of_stalk_le
    intro y
    rw [AlgebraicGeometry.IdealSheafData.stalk_pow]
    by_cases same : y = x
    · subst y; rwa [here]
    · have outside : y ∉ P.support := by
        change y ∉ (P.support : Set X)
        rw [show (P.support : Set X) = {x} from Scheme.IdealSheafData.coe_support_vanishingIdeal _]
        exact same
      rw [(AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support P y).2 outside,Ideal.top_pow]
      exact le_top

/-- Failure of original anticanonical generation yields an actual fixed integral
curve over the original field or a point with zero first jet for every section. -/
theorem anticanonicalFailure_fixedCurve_or_allSecondOrder
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (d : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle s)
    letI inv : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 inv
    let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber s = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ L : X.picardGroup, X.picardClass H cls = m • L} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H,⊤) → Γ(H,⊤)) →
    (∃ B : X.IdealSheafData, IsIntegral B.subscheme ∧ topologicalKrullDim B.subscheme = 1 ∧
      (B.support : Set X) ⊆ (U : Set X)ᶜ) ∨ ∃ (x : X) (closed : IsClosed ({x} : Set X)), x ∉ U ∧
      ∀ a : Γ(H,⊤), zeroScheme X H a ≤ (Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X))^2 := by
  let H := sheafDual (canonicalBundle s)
  letI inv : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s d
  let U := ⨆ a : Γ(H,⊤), nonvanishingOpen X H a
  refine fun ample rho idx fail => ?_
  let Z := (U : Set X)ᶜ
  have zc : IsClosed Z := U.isOpen.isClosed_compl
  by_cases fin : Z.Finite
  · letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
    letI : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding zc.isClosedEmbedding_subtypeVal
    letI : Fintype Z := fin.fintype
    letI : DiscreteTopology Z := JacobsonSpace.discreteTopology (Set.toFinite _)
    rcases anticanonicalFailure_infiniteBase_or_allSecondOrder s d ample rho idx fail with inf|⟨x,bx, jets⟩
    · exact False.elim (inf fin)
    · let z : Z := ⟨x,bx⟩
      have cl : IsClosed ({x} : Set X) := by
        simpa only [Set.image_singleton] using zc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete ({z} : Set Z))
      exact Or.inr ⟨x,cl,bx,fun a => (le_pointIdealSquare_iff_stalk _ cl).2 (jets a)⟩
  · letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    letI : IsNoetherian X := {}
    exact Or.inl (exists_integralClosedCurve_in_infiniteClosed (d := 3) d.le zc fin)
    
end FanoThreefolds.PanelE

end

