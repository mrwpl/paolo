import FanoThreefolds.PanelEResidualLciGeometry
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import FanoThreefolds.PanelEResidualClosedObstruction
import FanoThreefolds.PanelEResidualClosedPoints

section

open Set TopologicalSpace

namespace FanoThreefolds.PanelE

/-- A basic section along a curve can be chosen subject also to finitely many
proper linear conditions on the original sections. At the marked points a
single independent jet suffices. -/
theorem originalVector_basic_and_avoids_marks {k V Z ι : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [TopologicalSpace Z] [T0Space Z] [QuasiSober Z]
    [NoetherianSpace Z] [Finite ι] (dim : topologicalKrullDim Z ≤ 1)
    (K : Z → Submodule k V) (P : Z → V → Submodule k V)
    (proper : ∀ x v, P x v ≠ ⊤) (sub : ∀ x v, K x ≤ P x v) (self : ∀ x v, v ∈ P x v)
    (openOne : ∀ v, IsOpen {x : Z | v ∉ K x})
    (openTwo : ∀ v w, IsOpen {x : Z | v ∉ K x ∧ w ∉ P x v})
    (mark : ι → Submodule k V) (nontrivial : ∀ i, mark i ≠ ⊤) :
    ∃ v : V, (∀ x : Z, v ∉ K x) ∧ ∀ i : ι, v ∉ mark i := by
  classical
  obtain ⟨v,live⟩ := originalVector_avoids_curve_fibres dim K P proper sub self openOne openTwo
  let C := irreducibleComponents Z
  letI : Finite C := NoetherianSpace.finite_irreducibleComponents.to_subtype
  choose eta gen using fun c : C => QuasiSober.sober c.2.1 (isClosed_of_mem_irreducibleComponents _ c.2)
  let terms : C ⊕ ι → Submodule k V := Sum.elim (fun c => P (eta c) v) mark
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top terms (fun a => by
    cases a with
    | inl c => exact proper _ _
    | inr i => exact nontrivial i)
  let good : Set Z := {x | v ∉ K x ∧ w ∉ P x v}
  have finiteBad : goodᶜ.Finite := Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset
    dim (openTwo v w).isClosed_compl (fun c hc all =>
      (all (gen (⟨c,hc⟩ : C)).mem) ⟨live _,hw (Sum.inl ⟨c,hc⟩)⟩)
  have atMostOne (L : Submodule k V) (initial : v ∉ L ∨ w ∉ L) :
      Set.Subsingleton {c : k | v+c • w ∈ L} := by
    intro a ha b hb
    by_contra ne
    have diff : (a-b) • w ∈ L := by
      have both := L.sub_mem (show v + a • w ∈ L from ha) (show v + b • w ∈ L from hb)
      simpa only [sub_smul,add_sub_add_left_eq_sub] using both
    have hwL := (L.smul_mem_iff (sub_ne_zero.mpr ne)).mp diff
    have hvL : v ∈ L := (L.add_mem_iff_left (L.smul_mem a hwL)).mp ha
    exact initial.elim (fun h => h hvL) (fun h => h hwL)
  let bad1 := ⋃ x ∈ goodᶜ, {c : k | v+c • w ∈ K x}
  let bad2 := ⋃ i : ι, {c : k | v+c • w ∈ mark i}
  have f1 : bad1.Finite := finiteBad.biUnion fun x _ => (atMostOne _ (Or.inl (live x))).finite
  have f2 : bad2.Finite := Set.finite_iUnion fun i => (atMostOne _ (Or.inr (hw (Sum.inr i)))).finite
  obtain ⟨c,hc⟩ := (f1.union f2).exists_notMem
  refine ⟨v+c • w,?_,?_⟩
  · intro x dead
    by_cases hx : x ∈ good
    · by_cases z : c = 0
      · exact live x (by simpa [z] using dead)
      · exact hx.2 (((P x v).smul_mem_iff z).mp
          (((P x v).add_mem_iff_right (self x v)).mp ((sub x v) dead)))
    · exact hc (Or.inl (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,dead⟩⟩))
  · intro i hi
    exact hc (Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩))

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing Set
open Stacks.ImmersionEvaluationSurjective (baseGerm)

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- Choose a single original section basic in the two-generated base stalks on
the given open and with nonzero first jet at every excluded point. The latter
jets are conditions on the original ambient smooth scheme, before any cut. -/
theorem exists_original_basic_section_transverse_at_punctures {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ Spec (.of k)) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (nz : ∃ t : Γ(A,⊤), t ≠ 0)
    (U : X.Opens) (finite : ((U : Set X)ᶜ).Finite) :
    let I := fixedCompleteBaseIdeal A
    topologicalKrullDim I.subscheme ≤ 1 →
    (∀ x ∈ I.support, x ∈ U → let J := AlgebraicGeometry.IdealSheafData.stalk I x
      (∃ a b : X.presheaf.stalk x, J = Ideal.span {a,b}) ∧ ¬ J.IsPrincipal) →
    (∀ x : X, x ∉ U → ¬ AlgebraicGeometry.IdealSheafData.stalk I x ≤ maximalIdeal (X.presheaf.stalk x)^2) →
    ∃ t : Γ(A,⊤), t ≠ 0 ∧
      (∀ x ∈ I.support, x ∈ U → ¬ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A t) x ≤
        maximalIdeal (X.presheaf.stalk x) * AlgebraicGeometry.IdealSheafData.stalk I x) ∧
      ∀ x : X, x ∉ U → ¬ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A t) x ≤
        maximalIdeal (X.presheaf.stalk x)^2 := by
  classical
  intro I dim two jet
  letI : IsLocallyNoetherian X := (inferInstance : AlgebraicGeometry.IsNoetherian X).toIsLocallyNoetherian
  letI : CompactSpace X := (inferInstance : AlgebraicGeometry.IsNoetherian X).toCompactSpace
  let V := globalSectionsOverField k s A
  let R (x : X) := X.presheaf.stalk x
  letI (x : X) : Algebra k (R x) := (baseGerm s x).toAlgebra
  let J (x : X) : Ideal (R x) := AlgebraicGeometry.IdealSheafData.stalk I x
  let e (x : X) : V →ₗ[k] R x := originalBaseCoefficient s A x (pairFrameAt A x)
  have span (x : X) : J x = Ideal.span (Set.range (e x)) :=
    Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A (id : Γ(A,⊤) → Γ(A,⊤)) x
      (pairFrameAt A x).chart (pairFrameAt A x).mem (pairFrameAt A x).equiv
  have element (x : X) (v : V) : e x v ∈ J x := by
    rw [span]; exact Ideal.subset_span (Set.mem_range_self v)
  have eqCut (x : X) (v : V) : AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A v) x = Ideal.span {e x v} :=
    Stacks.Divisors.stalk_zeroScheme_eq_span_germ A v (pairFrameAt A x).chart
      (pairFrameAt A x).equiv _ rfl x (pairFrameAt A x).mem
  let H := I.subschemeι ⁻¹ᵁ U
  let Z := H.toScheme
  let i : Z ⟶ X := H.ι ≫ I.subschemeι
  have base (z : Z) : i z ∈ I.support := z.1.2
  have on (z : Z) : i z ∈ U := z.2
  letI : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  letI : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  letI : IsNoetherian I.subscheme := {}
  let K (z : Z) := ((maximalIdeal (R (i z)) * J (i z)).restrictScalars k).comap (e (i z))
  let P (z : Z) (v : V) := ((Ideal.span {e (i z) v} ⊔ maximalIdeal (R (i z)) * J (i z) :
    Ideal (R (i z))).restrictScalars k).comap (e (i z))
  have fg (x : X) : (J x).FG := by
    letI : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
    exact Ideal.fg_of_isNoetherianRing _
  have prop (z : Z) (v : V) : P z v ≠ ⊤ := by
    intro full
    apply localBase_not_le_one_generator (fg (i z)) (two _ (base z) (on z)).2 (element _ v)
    calc J (i z) = Ideal.span (range (e (i z))) := span _
         _ ≤ _ := Ideal.span_le.mpr (by
           rintro _ ⟨w,rfl⟩
           exact (show w ∈ P z v from full ▸ Submodule.mem_top))
  have pOpen (v w : V) : IsOpen {z : Z | v ∉ K z ∧ w ∉ P z v} := by
    let F := zeroScheme X A v ⊔ zeroScheme X A w
    have le : F ≤ I := sup_le (le_iSup (fun a : Γ(A,⊤) => zeroScheme X A a) v)
      (le_iSup (fun a : Γ(A,⊤) => zeroScheme X A a) w)
    have eq : {z : Z | v ∉ K z ∧ w ∉ P z v} = i ⁻¹'
        {x : X | AlgebraicGeometry.IdealSheafData.stalk F x = J x} := by
      ext z
      change (e (i z) v ∉ maximalIdeal (R (i z)) * J (i z) ∧
        e (i z) w ∉ Ideal.span {e (i z) v} ⊔ maximalIdeal (R (i z)) * J (i z)) ↔
        AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A v ⊔ zeroScheme X A w) (i z) = J (i z)
      rw [AlgebraicGeometry.IdealSheafData.stalk_sup,eqCut,eqCut,← Ideal.span_insert]
      exact (localBase_pair_generates_iff (fg _) (two _ (base z) (on z)).2
        (two _ (base z) (on z)).1 (element _ v) (element _ w)).symm.trans eq_comm
    rw [eq]
    exact (isOpen_equalBaseStalks F I le).preimage i.continuous
  have kOpen (v : V) : IsOpen {z : Z | v ∉ K z} := by
    have eq : {z : Z | v ∉ K z} = ⋃ w : V, {z : Z | v ∉ K z ∧ w ∉ P z v} := by
      ext z
      simp only [mem_setOf_eq,mem_iUnion]
      constructor
      · intro fresh
        obtain ⟨w,hw⟩ := SetLike.exists_notMem_of_ne_top (P z v) (prop z v) rfl
        exact ⟨w,fresh,hw⟩
      · rintro ⟨_,fresh,_⟩; exact fresh
    rw [eq]; exact isOpen_iUnion (pOpen v)
  have sub (z : Z) (v : V) : K z ≤ P z v := by
    intro w hw
    exact (show maximalIdeal (R (i z)) * J (i z) ≤
      Ideal.span {e (i z) v} ⊔ maximalIdeal (R (i z)) * J (i z) from le_sup_right) hw
  have self (z : Z) (v : V) : v ∈ P z v :=
    (show Ideal.span {e (i z) v} ≤ Ideal.span {e (i z) v} ⊔ maximalIdeal (R (i z)) * J (i z)
      from le_sup_left) (Ideal.mem_span_singleton_self _)
  let T := (U : Set X)ᶜ
  letI : Finite T := finite.to_subtype
  let K₂ (x : X) := (((maximalIdeal (R x))^2 : Ideal (R x)).restrictScalars k).comap (e x)
  let marks : T ⊕ Unit → Submodule k V := Sum.elim (fun y => K₂ y.1) (fun _ => ⊥)
  have marksProper (a : T ⊕ Unit) : marks a ≠ ⊤ := by
    cases a with
    | inl y =>
      intro full
      apply jet y.1 y.2
      change J y.1 ≤ maximalIdeal (R y.1)^2
      rw [span y.1]
      exact Ideal.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact (show v ∈ marks (Sum.inl y) from full ▸ Submodule.mem_top))
    | inr o =>
      intro full
      obtain ⟨v,hv⟩ := (show ∃ v : V, v ≠ 0 from nz)
      have mem : v ∈ (⊥ : Submodule k V) :=
        (show v ∈ marks (Sum.inr o) from full ▸ Submodule.mem_top)
      exact hv ((Submodule.mem_bot k).mp mem)
  have small : topologicalKrullDim Z ≤ 1 := H.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim
  obtain ⟨v,hv,hm⟩ := originalVector_basic_and_avoids_marks small K P prop sub self kOpen pOpen marks marksProper
  refine ⟨v,?_,?_,?_⟩
  · intro zero
    exact hm (Sum.inr ()) (show v ∈ (⊥ : Submodule k V) from
      (Submodule.mem_bot k).mpr (show v = (0 : V) from zero))
  · intro x hx hu
    let z : Z := ⟨(⟨x,hx⟩ : I.subscheme),hu⟩
    rw [eqCut,Ideal.span_singleton_le_iff_mem]
    exact hv z
  · intro x hx
    rw [eqCut,Ideal.span_singleton_le_iff_mem]
    exact hm (Sum.inl (⟨x,hx⟩ : T))

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance residualCartierPuncturesMonoidal (S : Scheme.{u}) :
    MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- The scheme-theoretic closure of the Cartier part of a specified ideal is a
Cartier divisor across factorial punctures. Its ideal contains the full original
ideal, including the punctual conditions at points outside the open. -/
theorem residualCartier_regularPunctures_closure {S : Scheme.{u}} [IsLocallyNoetherian S]
    (J : S.IdealSheafData) (U : S.Opens)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor (J.comap U.ι))
    (factorial : ∀ x : S, x ∉ U → UniqueFactorizationMonoid (S.presheaf.stalk x)) :
    let B := (J.comap U.ι).map U.ι
    Stacks.Divisors.IsEffectiveCartierDivisor B ∧ J ≤ B ∧ B.comap U.ι = J.comap U.ι := by
  let D := J.comap U.ι
  refine ⟨?_,Scheme.IdealSheafData.le_map_comap J U.ι,ker_comap_eq_of_isOpenImmersion U D⟩
  apply isEffectiveCartierDivisor_of_stalk_regular_principal
  intro x _
  by_cases hx : x ∈ U
  · exact exists_isRegular_stalk_ker_eq_span_of_mem U D cart x hx
  · letI := factorial x hx
    exact exists_isRegular_stalk_ker_eq_span_of_uniqueFactorization U D cart x

/-- On every point where the complete original base ideal agrees with the
fixed Cartier factor, some original divided section is nonvanishing. This
statement also applies at singular points of the ambient integral scheme. -/
theorem residualFree_on_cartierAgreement {S : Scheme.{u}} [IsIntegral S]
    (G M : S.Modules) [Stacks.Ample.IsInvertibleModule S G] [Stacks.Ample.IsInvertibleModule S M]
    (B : S.IdealSheafData) [eff : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G)
    (onto : Function.Surjective ((fixedResidualMultiply M B ≫ e.hom).app ⊤))
    (U : S.Opens) (agree : B.comap U.ι = (fixedCompleteBaseIdeal G).comap U.ι) :
    ∀ x ∈ U, ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a := by
  let J := fixedCompleteBaseIdeal M
  have mult : fixedCompleteBaseIdeal G ≤ B * J := by
    apply iSup_le
    intro t
    obtain ⟨v,rfl⟩ := onto t
    by_cases h : v = 0
    · rw [h,map_zero,AlgebraicGeometry.zeroScheme_zero]; exact bot_le
    · rw [fixedResidual_zeroScheme_mul M G B e v h]
      exact fun V => Ideal.mul_mono_right ((le_iSup (fun a : Γ(M,⊤) => zeroScheme S M a) v :
        zeroScheme S M v ≤ J) V)
  have bound : (fixedCompleteBaseIdeal G).comap U.ι ≤ (B * J).comap U.ι :=
    Scheme.IdealSheafData.comap_mono U.ι mult
  rw [← agree,comap_mul] at bound
  intro x hx
  have avoid := fixedCartier_notMem_support_of_le_mul _ _
    (Stacks.Divisors.isPullbackDefined_of_flat U.ι B eff) bound (⟨x,hx⟩ : U.toScheme)
  rw [Scheme.IdealSheafData.support_comap] at avoid
  have outside : x ∉ J.support := avoid
  have someSection : ¬ ∀ a : Γ(M,⊤), x ∈ (zeroScheme S M a).support := by
    simpa only [J,fixedCompleteBaseIdeal,Scheme.IdealSheafData.support_iSup,Closeds.mem_iInf] using outside
  obtain ⟨a,ha⟩ := not_forall.mp someSection
  exact ⟨a,(mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M a x).mpr
    (fun h => ha (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp h))⟩

/-- A system Cartier on an open with regular complement has a genuine global
fixed divisor. Division gives a bijection on all original sections, and the
resulting complete residual system is generated throughout the given open. -/
theorem residualFixedFactor_across_regularPunctures {S : Scheme.{u}} [IsIntegral S]
    [IsLocallyNoetherian S] (G : S.Modules) [Stacks.Ample.IsInvertibleModule S G]
    (w : G.sections) (nw : w.eval (op ⊤) ≠ 0) (U : S.Opens)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor ((fixedCompleteBaseIdeal G).comap U.ι))
    (regular : ∀ x : S, x ∉ U → IsRegularLocalRing (S.presheaf.stalk x)) :
    let B := ((fixedCompleteBaseIdeal G).comap U.ι).map U.ι
    ∃ (_ : Stacks.Divisors.IsEffectiveCartierDivisor B) (M : S.Modules)
      (invM : Stacks.Ample.IsInvertibleModule S M), letI := invM
      ∃ e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G, fixedCompleteBaseIdeal G ≤ B ∧
        B.comap U.ι = (fixedCompleteBaseIdeal G).comap U.ι ∧
        Function.Bijective ((fixedResidualMultiply M B ≫ e.hom).app ⊤) ∧
        ∀ x ∈ U, ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a := by
  let B := ((fixedCompleteBaseIdeal G).comap U.ι).map U.ι
  obtain ⟨eff,le,agree⟩ := residualCartier_regularPunctures_closure (fixedCompleteBaseIdeal G) U cart
    (fun x hx => by letI := regular x hx; exact IsRegularLocalRing.uniqueFactorizationMonoid _)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor B := eff
  obtain ⟨M,invM,⟨e⟩⟩ := exists_fixedResidual_line G w nw B eff le
  letI : Stacks.Ample.IsInvertibleModule S M := invM
  have bij := fixedResidual_sections_bijective M G B le e
  exact ⟨eff,M,invM,e,le,agree,bij,residualFree_on_cartierAgreement G M B e bij.surjective U agree⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original base is Cartier on the indicated part of the first member
when its equation is basic there. The first member may be singular there. -/
theorem residualBase_cartier_on_basic_open {X : Scheme.{u}} (I D : X.IdealSheafData)
    [IsIntegral D.subscheme] [IsLocallyNoetherian D.subscheme]
    (W : D.subscheme.Opens)
    (generic : AlgebraicGeometry.IdealSheafData.stalk (I.comap D.subschemeι)
      (genericPoint D.subscheme) = ⊤)
    (basic : ∀ y ∈ W, y ∈ (I.comap D.subschemeι).support →
      let x := D.subschemeι y
      let J := AlgebraicGeometry.IdealSheafData.stalk I x
      (∃ a b : X.presheaf.stalk x, J = Ideal.span {a,b}) ∧
      ∃ t ∈ J, AlgebraicGeometry.IdealSheafData.stalk D x = Ideal.span {t} ∧
        t ∉ maximalIdeal (X.presheaf.stalk x) * J) :
    Stacks.Divisors.IsEffectiveCartierDivisor ((I.comap D.subschemeι).comap W.ι) := by
  let B := I.comap D.subschemeι
  have localGenerator (y : D.subscheme) (yw : y ∈ W) (hy : y ∈ B.support) :
      ∃ z : D.subscheme.presheaf.stalk y, _root_.IsRegular z ∧
        AlgebraicGeometry.IdealSheafData.stalk B y = Ideal.span {z} := by
    let x := D.subschemeι y
    let q := (D.subschemeι.stalkMap y).hom
    let J := AlgebraicGeometry.IdealSheafData.stalk I x
    obtain ⟨pair, t, ht, eqn, outside⟩ := basic y yw hy
    obtain ⟨w, generated⟩ := primitive_element_in_two_generated_ideal J ht outside pair
    have kernel : RingHom.ker q = AlgebraicGeometry.IdealSheafData.stalk D x :=
      (AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion D.subschemeι y).symm.trans
        (congrArg (fun K : X.IdealSheafData => AlgebraicGeometry.IdealSheafData.stalk K x)
          D.ker_subschemeι)
    have qt : q t = 0 := RingHom.mem_ker.mp
      ((kernel.trans eqn).symm ▸ Ideal.mem_span_singleton_self t)
    have image : AlgebraicGeometry.IdealSheafData.stalk B y = Ideal.span {q w} := by
      change AlgebraicGeometry.IdealSheafData.stalk (I.comap D.subschemeι) y = _
      rw [AlgebraicGeometry.stalk_comap]
      change Ideal.map q J = _
      rw [generated, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, qt]
      rw [Ideal.span_insert,Ideal.span_singleton_zero,bot_sup_eq]
    refine ⟨q w, isRegular_iff_ne_zero.mpr (fun zero => ?_), image⟩
    have bot : AlgebraicGeometry.IdealSheafData.stalk B y = ⊥ := by
      rw [image,zero,Ideal.span_singleton_zero]
    have h := idealStalk_generization B (genericPoint_specializes y)
    rw [bot, Ideal.map_bot, generic] at h
    exact top_ne_bot h
  apply isEffectiveCartierDivisor_of_stalk_regular_principal
  intro z hz
  have yb : W.ι z ∈ B.support := by
    rwa [Scheme.IdealSheafData.support_comap] at hz
  obtain ⟨f, reg, gen⟩ := localGenerator (W.ι z) z.2 yb
  haveI : IsIso (W.ι.stalkMap z) := by
    rw [← W.stalkIso_inv]
    exact (W.stalkIso z).isIso_inv
  let e := (asIso (W.ι.stalkMap z)).commRingCatIsoToRingEquiv
  letI : IsDomain (W.toScheme.presheaf.stalk z) := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have transported : _root_.IsRegular ((W.ι.stalkMap z).hom f) := by
    apply isRegular_iff_ne_zero.mpr
    change e f ≠ 0
    simpa only [map_zero] using e.injective.ne (isRegular_iff_ne_zero.mp reg)
  refine ⟨(W.ι.stalkMap z).hom f, transported, ?_⟩
  rw [AlgebraicGeometry.stalk_comap, gen, Ideal.map_span, Set.image_singleton]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- The actual open of the original threefold where the complete base ideal
can be generated by two germs. -/
def completeBase_twoGeneratorOpen {X : Scheme.{u}} [IsLocallyNoetherian X]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] : X.Opens :=
  ⟨{x | ∃ a b : X.presheaf.stalk x, AlgebraicGeometry.IdealSheafData.stalk
    (fixedCompleteBaseIdeal A) x = Ideal.span {a,b}}, isOpen_completeBase_twoGenerated A⟩

local elab "mixedMemberGeneric%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEResidualLciGeometry `FanoThreefolds.PanelE.curveBase_misses_surface_generic)

/-- If the exceptional base stalks are finite and have an original first jet,
one original anticanonical member has a global Cartier fixed divisor. Its
scheme-theoretic base agrees with that divisor away from regular punctures;
the member itself is allowed to be singular elsewhere. -/
theorem exists_originalMember_cartierBase_off_regularPunctures
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    let U := completeBase_twoGeneratorOpen A
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ((U : Set X)ᶜ).Finite →
    (∀ x : X, x ∉ U → ¬ AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤
      maximalIdeal (X.presheaf.stalk x)^2) →
    ∃ t : A.sections, t.eval (op ⊤) ≠ 0 ∧
      let D := zeroScheme X A (t.eval (op ⊤))
      let W := D.subschemeι ⁻¹ᵁ U
      let G := (Scheme.Modules.pullback D.subschemeι).obj A
      letI := isInvertible_pullbackObj D.subschemeι A
      let J := fixedCompleteBaseIdeal G
      let B := (J.comap W.ι).map W.ι
      IsIntegral D.subscheme ∧ ((W : Set D.subscheme)ᶜ).Finite ∧
        (∀ y : D.subscheme, y ∉ W → IsRegularLocalRing (D.subscheme.presheaf.stalk y)) ∧
        Stacks.Divisors.IsEffectiveCartierDivisor B ∧ J ≤ B ∧ B.comap W.ι = J.comap W.ι := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  let U := completeBase_twoGeneratorOpen A
  refine fun ample rho index finite jet => ?_
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := {}
  let I := fixedCompleteBaseIdeal A
  have small := anticanonicalBaseSubscheme_dimension_le_one s dim ample rho index I.subscheme I.subschemeι
    ((fixedCompleteBaseIdeal_le_iff A I).mp le_rfl)
  obtain ⟨t₀,_,nz₀,_,_,_⟩ := exists_anticanonicalRegularPair s dim ample rho index
  have primes := indexOneAnticanonicalGenerator s dim ample rho index
  have memberInt (t : A.sections) (nz : t.eval (op ⊤) ≠ 0) :=
    primitiveAmpleMember_isIntegral s dim A ample primes t nz
  have memberCart (t : A.sections) (nz : t.eval (op ⊤) ≠ 0) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2
      (isRegularSection_of_eval_top_ne_zero A t nz)
  let D₀ := zeroScheme X A (t₀.eval (op ⊤))
  letI : IsIntegral D₀.subscheme := memberInt t₀ nz₀
  have nonprincipal := curveBase_stalk_not_principal I D₀ (memberCart t₀ nz₀)
    (le_iSup (fun w : Γ(A,⊤) => zeroScheme X A w) _) small
    (topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D₀ (memberCart t₀ nz₀) (d := 2) dim)
  obtain ⟨v,nv,basic,first⟩ := exists_original_basic_section_transverse_at_punctures s A
    ⟨t₀.eval (op ⊤),nz₀⟩ U finite small (fun x hx hu => ⟨hu,nonprincipal x hx⟩) jet
  let t := Stacks.SheafOfModules.sectionsOfTop A v
  have eval : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top A v
  have nt := eval.trans_ne nv
  let D := zeroScheme X A (t.eval (op ⊤))
  let W := D.subschemeι ⁻¹ᵁ U
  let G := (Scheme.Modules.pullback D.subschemeι).obj A
  letI := isInvertible_pullbackObj D.subschemeι A
  letI : IsIntegral D.subscheme := memberInt t nt
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have div := memberCart t nt
  have ds := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D div (d := 2) dim
  have le : D ≤ I := le_iSup (fun w : Γ(A,⊤) => zeroScheme X A w) _
  have wd : ((W : Set D.subscheme)ᶜ).Finite := finite.preimage D.subschemeι.isClosedEmbedding.injective.injOn
  have regular (y : D.subscheme) (hy : y ∉ W) : IsRegularLocalRing (D.subscheme.presheaf.stalk y) := by
    apply (cartierMember_regularStalk_iff_firstJet (isRegular_of_smooth_over_field s) D div y).2
    simpa only [D,eval] using first (D.subschemeι y) hy
  have original : Stacks.Divisors.IsEffectiveCartierDivisor ((I.comap D.subschemeι).comap W.ι) := by
    apply residualBase_cartier_on_basic_open I D W (mixedMemberGeneric% I D small ds)
    intro y yw yb
    let x := D.subschemeι y
    have xb : x ∈ I.support := by rwa [Scheme.IdealSheafData.support_comap] at yb
    have xu : x ∈ U := yw
    obtain ⟨f,_,gen⟩ := Stacks.Divisors.exists_isRegular_stalk_eq_span_of_isEffectiveCartierDivisor D div x
    have inf : f ∈ AlgebraicGeometry.IdealSheafData.stalk D x := gen ▸ Ideal.mem_span_singleton_self f
    refine ⟨xu,f,AlgebraicGeometry.IdealSheafData.stalk_mono le x inf,gen,?_⟩
    intro inside
    apply basic x xb xu
    have inc := gen.le.trans ((Ideal.span_singleton_le_iff_mem _).mpr inside)
    simpa only [D,eval] using inc
  have onto := (anticanonicalMemberKernel s dim A (Iso.refl A) ample t nt).1
  have comp := completeBaseIdeal_comap_of_onto D.subschemeι A onto
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor ((fixedCompleteBaseIdeal G).comap W.ι) := comp ▸ original
  refine ⟨t,nt,memberInt t nt,wd,regular,?_⟩
  exact residualCartier_regularPunctures_closure (fixedCompleteBaseIdeal G) W cart
    (fun y hy => by letI := regular y hy; exact IsRegularLocalRing.uniqueFactorizationMonoid _)

end FanoThreefolds.PanelE

end

