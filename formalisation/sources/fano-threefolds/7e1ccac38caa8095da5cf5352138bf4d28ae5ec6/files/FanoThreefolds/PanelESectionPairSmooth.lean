import FanoThreefolds.PanelESectionPairCharts
import FanoThreefolds.PanelESectionJets
import MMP.AlgebraicGeometry.Morphisms.GenericSmoothness
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.Intersection.TorFormula.IntersectionMultiplicity
import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import FanoThreefolds.PanelEAnticanonicalSectionCurve

section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Stacks.ImmersionEvaluationSurjective (baseGerm)
open Stacks.Chow.BertiniChain (familyCut)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

structure PairAffineFrame {X : Scheme.{u}} (A : X.Modules) (x : X) where
  chart : X.affineOpens
  mem : x ∈ chart.1
  equiv : Γ(A,chart.1) ≃ₗ[Γ(X,chart.1)] Γ(X,chart.1)

noncomputable def pairFrameAt {X : Scheme.{u}} (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (x : X) : PairAffineFrame A x := Classical.choice (by
  obtain ⟨U,hx,e,-⟩ := Stacks.Chow.exists_affineOpen_linearEquiv_isStalkBasis A x
  exact ⟨⟨U,hx,e⟩⟩)

noncomputable def originalTripleJet {X : Scheme.{u}} (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (v : Fin 3 → Γ(A,⊤)) (x : X) (i : Fin 3) :
    X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ 2 :=
  let frame := pairFrameAt A x
  pairFrameJet A frame.chart frame.equiv x frame.mem (v i)

def OriginalPairHasIndependentJets {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) (x : X) : Prop :=
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  let l := originalTripleJet A v x
  l 0 - p 0 • l 2 ≠ 0 ∧ l 1 - p 1 • l 2 ∉ k ∙ (l 0 - p 0 • l 2)

/-- A finite common cut of length at most two on a smooth threefold fixes no singular
point of the new two-section cut. Both equations are chosen over k inside an arbitrarily
prescribed nonempty open of the actual affine parameter plane. -/
theorem exists_originalPair_regular_at_finiteBase {k : Type u} [Field k] [IsAlgClosed k] [Infinite k]
    {X T : Scheme.{u}} [IrreducibleSpace X] (s : X ⟶ Spec (.of k)) [Smooth s]
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (v : Fin 3 → Γ(A,⊤)) (r : T ⟶ X) [IsClosedImmersion r]
    (cut : r.ker = familyCut A v) [IsFinite (r ≫ s)]
    (two : Module.finrank k (cohomologyOverField k (r ≫ s) (SheafOfModules.unit T.ringCatSheaf) 0) ≤ 2)
    (U : (Spec (.of (MvPolynomial (Fin 2) k))).Opens) (hu : U.1.Nonempty) :
    ∃ p : Fin 2 → k, Set.range (Spec.map (CommRingCat.ofHom (MvPolynomial.eval p))) ⊆ U.1 ∧
      (∀ z : T, OriginalPairHasIndependentJets s A v p (r z)) ∧
      ∀ {Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j],
        j.ker = familyCut A (originalPairSections s A v p) →
        ∀ y : Y, j y ∈ Set.range r → IsRegularLocalRing (Y.presheaf.stalk y) := by
  classical
  letI : Finite T := finite_of_isFinite_over_field k (r ≫ s)
  let R (z : T) := X.presheaf.stalk (r z)
  letI : ∀ z : T, Algebra k (R z) := fun z => (baseGerm s (r z)).toAlgebra
  let V (z : T) := R z ⧸ maximalIdeal (R z) ^ 2
  letI : ∀ z, AddCommGroup (V z) := fun z => inferInstanceAs (AddCommGroup (R z ⧸ _))
  letI : ∀ z, Module k (V z) := fun z => inferInstanceAs (Module k (R z ⧸ maximalIdeal (R z) ^ 2))
  let l := fun z : T => originalTripleJet A v (r z)
  have rank (z : T) : 2 ≤ Module.finrank k (Submodule.span k (Set.range (l z))) :=
    let f := pairFrameAt A (r z)
    finiteFamilyCut_two_le_jetRank s dim A v r cut two z f.chart f.mem f.equiv
  obtain ⟨p,hp,hz⟩ := exists_pairParameters_in_open V l rank U hu
  have jets (z : T) : OriginalPairHasIndependentJets s A v p (r z) := hz z
  refine ⟨p,hp,jets,?_⟩
  intro Y j _ hj y hbase
  obtain ⟨z,he⟩ := hbase
  have h : OriginalPairHasIndependentJets s A v p (j y) := he ▸ jets z
  have closed : IsClosed ({j y} : Set X) := by
    rw [← he]
    simpa only [Set.image_singleton] using r.isClosedMap ({z} : Set T)
      (isClosed_singleton_of_isFinite_of_subsingleton (r ≫ s) z)
  let f := pairFrameAt A (j y)
  exact originalPair_regularAt_of_independentJets s A v p j hj y closed f.chart f.mem f.equiv h.1 h.2

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Chow.BertiniChain (familyCut)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Base change of a morphism smooth above an open, along a point whose image lies
in that open. The point and the second projection can be original-field maps. -/
private theorem smooth_actual_fibre {V W T B : Scheme.{u}} (f : V ⟶ T) (g : B ⟶ T)
    (a : W ⟶ V) (b : W ⟶ B) (cart : IsPullback a b f g)
    (D : T.Opens) [Smooth (f ∣_ D)] (inside : Set.range g ⊆ D) : Smooth b := by
  have h : Set.range g ⊆ Set.range D.ι := by simpa only [Scheme.Opens.range_ι] using inside
  let q := IsOpenImmersion.lift D.ι g h
  have overD : q ≫ D.ι = g := IsOpenImmersion.lift_fac _ _ _
  let square := (isPullback_morphismRestrict f D).flip
  let j := square.lift a (b ≫ q) (by simpa only [Category.assoc,overD] using cart.w)
  have hj : j ≫ (f ⁻¹ᵁ D).ι = a := square.lift_fst _ _ _
  have hc : j ≫ f ∣_ D = b ≫ q := square.lift_snd _ _ _
  have small : IsPullback j b (f ∣_ D) q :=
    IsPullback.of_right (h₁₂ := (f ⁻¹ᵁ D).ι) (h₂₂ := D.ι) (by rwa [hj,overD]) hc square
  exact MorphismProperty.of_isPullback (P := @Smooth) small inferInstance

/-- The ratio morphism on a denominator chart of a smooth integral variety is
generically smooth in characteristic zero. This yields smoothness over the original
field on the corresponding open part of the actual two-section cut. -/
theorem originalPair_exists_smooth_chart {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [Smooth s] (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (v : Fin 3 → Γ(A,⊤)) (U : X.affineOpens)
    (hU : U.1 ≤ nonvanishingOpen X A (v 2)) :
    ∃ D : (Spec (.of (MvPolynomial (Fin 2) k))).Opens, D.1.Nonempty ∧
      ∀ p : Fin 2 → k, Set.range (Spec.map (CommRingCat.ofHom (MvPolynomial.eval p))) ⊆ D.1 →
        let W := familyCut A (originalPairSections s A v p)
        Smooth (W.subschemeCover.f U ≫ W.subschemeι ≫ s) := by
  classical
  let R := Γ(X,U.1)
  letI : Algebra k R := (pairGroundOn s U.1).toAlgebra
  let V := Spec (.of R)
  let T := Spec (.of (MvPolynomial (Fin 2) k))
  by_cases hv : Nonempty V
  · letI : Nonempty V := hv
    letI : IsIntegral V := isIntegral_of_isOpenImmersion U.2.fromSpec
    letI : V.Over (Spec (.of k)) := ⟨U.2.fromSpec ≫ s⟩
    letI : T.Over (Spec (.of k)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 2) k)))⟩
    let f := Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) (pairChartRatio A v U.1 hU)).toRingHom)
    letI : f.IsOver (Spec (.of k)) := ⟨by
      change _ ≫ Spec.map _ = U.2.fromSpec ≫ s
      rw [pairGroundOn_over,← Spec.map_comp]
      apply congrArg Spec.map
      ext c
      exact (MvPolynomial.aeval (R := k) (pairChartRatio A v U.1 hU)).commutes c⟩
    letI : LocallyOfFiniteType (T ↘ Spec (.of k)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        (RingHom.finiteType_algebraMap.mpr inferInstance)
    letI : QuasiCompact (T ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact (Spec.map _))
    letI : Smooth (V ↘ Spec (.of k)) := inferInstanceAs (Smooth (U.2.fromSpec ≫ s))
    letI : QuasiCompact (V ↘ Spec (.of k)) := by
      change QuasiCompact (U.2.fromSpec ≫ s)
      rw [pairGroundOn_over]
      infer_instance
    obtain ⟨D,dense,_,smooth,_⟩ := MMP.exists_dense_smooth_restrict_of_smooth (K := k) f
    letI : Smooth (f ∣_ D) := smooth
    refine ⟨D,dense.nonempty,fun p hp => ?_⟩
    exact smooth_actual_fibre f _ _ _ (originalPair_chart_isPullback s A v p U hU) D hp
  · letI : IsEmpty V := not_nonempty_iff.mp hv
    refine ⟨⊤,⟨(⊥ : PrimeSpectrum (MvPolynomial (Fin 2) k)),Set.mem_univ _⟩,fun p _ => ?_⟩
    let W := familyCut A (originalPairSections s A v p)
    let Q := Spec (.of (R ⧸ W.ideal U))
    have empty : IsEmpty Q :=
      Function.isEmpty (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (W.ideal U))) : Q ⟶ V)
    let g : Q ⟶ Spec (.of k) := W.subschemeCover.f U ≫ W.subschemeι ≫ s
    exact @AlgebraicGeometry.instSmoothOfIsOpenImmersion Q (Spec (.of k)) g
      (@AlgebraicGeometry.isOpenImmersion_of_isEmpty Q (Spec (.of k)) g empty)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Submodule
open Stacks.Chow.BertiniChain (familyCut)
open Stacks.ImmersionEvaluationSurjective (baseGerm)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pair_span_with_last {R : Type*} [CommRing R] (c : Fin 3 → R) (b : Fin 2 → R) :
    Ideal.span (Set.range fun i : Fin 2 => c i.castSucc - b i * c 2) ⊔ Ideal.span {c 2} =
      Ideal.span (Set.range c) := by
  let J := Ideal.span (Set.range fun i : Fin 2 => c i.castSucc - b i * c 2) ⊔ Ideal.span {c 2}
  let I := Ideal.span (Set.range c)
  have all (i : Fin 3) : c i ∈ I := Ideal.subset_span ⟨i,rfl⟩
  have last : c 2 ∈ J :=
    (show Ideal.span {c 2} ≤ J from le_sup_right) (Ideal.subset_span (Set.mem_singleton _))
  have first (i : Fin 2) : c i.castSucc ∈ J := by
    have d : c i.castSucc - b i * c 2 ∈ J :=
      (show Ideal.span (Set.range fun a : Fin 2 => c a.castSucc - b a * c 2) ≤ J from
        le_sup_left) (Ideal.subset_span ⟨i,rfl⟩)
    simpa only [sub_add_cancel] using J.add_mem d (J.mul_mem_left (b i) last)
  apply le_antisymm
  · refine sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (all 2)))
    exact I.sub_mem (all i.castSucc) (I.mul_mem_left _ (all 2))
  · apply Ideal.span_le.mpr (Set.range_subset_iff.mpr _)
    intro i
    fin_cases i
    · exact first 0
    · exact first 1
    · exact last

/-- Adding the denominator equation to the two selected original sections cuts out
the original three-section base scheme, including its nilpotents. -/
theorem originalPair_sup_last {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) :
    familyCut A (originalPairSections s A v p) ⊔ zeroScheme X A (v 2) = familyCut A v := by
  apply AlgebraicGeometry.IdealSheafData.eq_of_stalk_eq
  intro x
  obtain ⟨U,hx,e,-⟩ := Stacks.Chow.exists_affineOpen_linearEquiv_isStalkBasis A x
  set c : Fin 3 → X.presheaf.stalk x := fun i => pairFrameGerm A U e x hx (v i)
  have last : AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A (v 2)) x = Ideal.span {c 2} :=
    Stacks.Divisors.stalk_zeroScheme_eq_span_germ A (v 2) U e _ rfl x hx
  rw [AlgebraicGeometry.IdealSheafData.stalk_sup,last,
    Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A v x U hx e,
    Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A (originalPairSections s A v p) x U hx e]
  change Ideal.span (Set.range fun i => pairFrameGerm A U e x hx (originalPairSections s A v p i)) ⊔
      Ideal.span {c 2} = Ideal.span (Set.range c)
  simp_rw [originalPair_frameGerm]
  exact pair_span_with_last c (fun i => baseGerm s x (p i))

/-- On the chosen two-section cut, the complement of the denominator chart is precisely
the image of the original common base locus. -/
theorem originalPair_range_on_denominator {k : Type u} [Field k] {X T : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) (r : T ⟶ X) [IsClosedImmersion r]
    (cut : r.ker = familyCut A v) :
    Set.range r = ((familyCut A (originalPairSections s A v p)).support : Set X) ∩
      (Stacks.NonvanishingOpen.nonvanishingOpen X A (v 2) : Set X)ᶜ := by
  have hr : (r.ker.support : Set X) = Set.range r := by
    rw [r.support_ker,r.isClosedMap.isClosed_range.closure_eq]
  rw [← hr,cut,← originalPair_sup_last s A v p,Scheme.IdealSheafData.support_sup]
  change _ ∩ ((zeroScheme X A (v 2)).support : Set X) = _ ∩ _
  congr 1
  ext x
  change x ∈ (zeroScheme X A (v 2)).supportSet ↔ x ∉ Stacks.Ample.nonvanishingLocus A (v 2)
  have iff := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme A (v 2) x
  exact ⟨fun h hn => iff.mp hn h,fun h => Classical.byContradiction (fun hn => h (iff.mpr hn))⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Chow.BertiniChain (familyCut)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On a smooth projective integral threefold with an ample polarization, a three-section
subsystem with finite zero scheme of length at most two admits an original-field
two-section cut which is smooth everywhere, including its finite base. -/
theorem exists_originalPair_smooth {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X T : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (ample : Scheme.Modules.IsAmple X A) (v : Fin 3 → Γ(A,⊤))
    (r : T ⟶ X) [IsClosedImmersion r] (cut : r.ker = familyCut A v) [IsFinite (r ≫ s)]
    (two : Module.finrank k (cohomologyOverField k (r ≫ s) (SheafOfModules.unit T.ringCatSheaf) 0) ≤ 2) :
    ∃ p : Fin 2 → k, (∀ z : T, OriginalPairHasIndependentJets s A v p (r z)) ∧
      let W := familyCut A (originalPairSections s A v p)
      Smooth (W.subschemeι ≫ s) := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let U : X.affineOpens := ⟨nonvanishingOpen X A (v 2),
    Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple A
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 ample)
      (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ s) (v 2)⟩
  obtain ⟨D,nonempty,smoothOpen⟩ := originalPair_exists_smooth_chart s A v U le_rfl
  obtain ⟨p,hp,jets,regularBase⟩ := exists_originalPair_regular_at_finiteBase s dim A v r cut two D nonempty
  let W := familyCut A (originalPairSections s A v p)
  let f := W.subschemeCover.f U
  letI : Smooth (f ≫ W.subschemeι ≫ s) := smoothOpen p hp
  letI : IsLocallyNoetherian W.subscheme := LocallyOfFiniteType.isLocallyNoetherian (W.subschemeι ≫ s)
  refine ⟨p,jets,smooth_of_isRegular_over_perfectField (W.subschemeι ≫ s)
    ((isRegular_iff_regular_stalks W.subscheme).2 ⟨inferInstance,fun y => ?_⟩)⟩
  by_cases h : W.subschemeι y ∈ U.1
  · have inside : y ∈ f.opensRange := by rw [W.opensRange_subschemeCover_map]; exact h
    obtain ⟨z,rfl⟩ := inside
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion f z).mp
      (isRegularLocalRing_stalk_of_smooth_over_field (f ≫ W.subschemeι ≫ s) z)
  · apply regularBase W.subschemeι W.ker_subschemeι y
    rw [originalPair_range_on_denominator s A v p r cut]
    refine ⟨?_,h⟩
    rw [← W.range_subschemeι]
    exact ⟨y,rfl⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Stacks.ImmersionEvaluationSurjective (baseGerm)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual first jet of a global section in an affine frame is linear over the
original field, with the original structure morphism on both sides. -/
noncomputable def globalPairJetLinear {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) (x : X) (f : PairAffineFrame A x) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
    globalSectionsOverField k s A →ₗ[k] (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ 2) := by
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  let act (r : Γ(X,⊤)) (t : Γ(A,⊤)) := r • t
  refine { toFun := fun t => pairFrameJet A f.chart f.equiv x f.mem t
           map_add' := fun t w => ?_
           map_smul' := fun b t => ?_ }
  · simp only [pairFrameJet,pairFrameGerm,map_add]
  · have scalar : (b • t : globalSectionsOverField k s A) = act (pairGroundTop s b) t := by
      change act (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom b) t = _
      exact congrArg (fun z : Γ(X,⊤) => act z t)
        (ConcreteCategory.congr_hom (appLE_top_top_eq_appTop s (by simp)) ((Scheme.ΓSpecIso (.of k)).inv b))
    change pairFrameJet A f.chart f.equiv x f.mem (b • t : globalSectionsOverField k s A) =
      b • pairFrameJet A f.chart f.equiv x f.mem t
    rw [scalar]
    unfold act pairFrameJet pairFrameGerm
    rw [Scheme.Modules.map_smul,f.equiv.map_smul,smul_eq_mul,map_mul,map_mul,Algebra.smul_def]
    congr 1
    change Ideal.Quotient.mk _ ((X.presheaf.germ f.chart.1 x f.mem).hom
      (pairGroundOn s f.chart.1 b)) = _
    rw [germ_pairGroundOn]
    rfl

/-- Independence at a single original base point implies nonvanishing of the first
original section and linear independence of the second in the actual complete system. -/
theorem originalPair_independent_in_sections {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) (x : X) (h : OriginalPairHasIndependentJets s A v p x) :
    let w := originalPairSections s A v p
    w 0 ≠ 0 ∧ (show globalSectionsOverField k s A from w 1) ∉
      Submodule.span k {show globalSectionsOverField k s A from w 0} := by
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  let f := pairFrameAt A x
  let j := globalPairJetLinear s A x f
  let w := originalPairSections s A v p
  have jets (i : Fin 2) : j (w i) =
      originalTripleJet A v x i.castSucc - p i • originalTripleJet A v x 2 :=
    originalPair_frameJet s A v p i f.chart f.equiv x f.mem
  have jet0 : j (w 0) = originalTripleJet A v x 0 - p 0 • originalTripleJet A v x 2 := by
    simpa only [show (0 : Fin 2).castSucc = (0 : Fin 3) by decide] using jets 0
  have jet1 : j (w 1) = originalTripleJet A v x 1 - p 1 • originalTripleJet A v x 2 := by
    simpa only [show (1 : Fin 2).castSucc = (1 : Fin 3) by decide] using jets 1
  refine ⟨fun e => h.1 ?_,fun e => h.2 ?_⟩
  · have ew : (show globalSectionsOverField k s A from w 0) = 0 := e
    exact jet0.symm.trans ((congrArg j ew).trans (map_zero j))
  · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp e
    change originalTripleJet A v x 1 - p 1 • originalTripleJet A v x 2 ∈
      k ∙ (originalTripleJet A v x 0 - p 0 • originalTripleJet A v x 2)
    change c • (show globalSectionsOverField k s A from w 0) =
      (show globalSectionsOverField k s A from w 1) at hc
    rw [← jet0, ← jet1]
    exact Submodule.mem_span_singleton.mpr ⟨c,(j.map_smul c _).symm.trans (congrArg j hc)⟩

end FanoThreefolds.PanelE

end
