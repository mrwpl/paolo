import FanoThreefolds.DegreeOneRegularPairCartier
import FanoThreefolds.PanelGRegularCutNumerics
import FanoThreefolds.GenerationSectionCurves
import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.NativeGenusBoundQuadricComponent
import FanoThreefolds.NativeGenusBoundImageDegree

section DegreeComponent

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace FanoThreefolds.PanelE.GenusSevenRecognition

private theorem mass_rigid {A : Type*} [Fintype A] (w : A) (m d : A → ℤ)
    (pos : ∀ x, 0 < m x) (good : ∀ x, 0 < d x)
    (v : ℤ) (sum : ∑ x, m x * d x = v) :
    d w ≤ v ∧ (v ≤ d w → Subsingleton A ∧ ∀ a, m a = 1) := by
  classical
  have lower : d w ≤ m w * d w := by
    have one : 1 ≤ m w := pos w
    exact (one_mul (d w)).ge.trans (mul_le_mul_of_nonneg_right one (good _).le)
  have each (a) : 0 < m a * d a := mul_pos (pos _) (good _)
  have bound : m w * d w ≤ v :=
    (Finset.single_le_sum (f := fun a => m a * d a) (fun a _ => (each a).le)
      (Finset.mem_univ w)).trans_eq sum
  refine ⟨lower.trans bound,fun upper => ?_⟩
  have only (a) : a = w := by
    by_contra ne
    have add := (Finset.sum_erase_add Finset.univ (fun a => m a * d a)
      (Finset.mem_univ w)).trans sum
    have h : m a * d a ≤ ∑ z ∈ Finset.univ.erase w, m z * d z :=
      Finset.single_le_sum (f := fun z => m z * d z) (fun z _ => (each z).le)
        (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    have := each a
    omega
  refine ⟨⟨fun x y => (only x).trans (only y).symm⟩,fun a => ?_⟩
  rw [only a]
  apply le_antisymm _ (pos w)
  by_contra! h
  have e := mul_lt_mul_of_pos_right h (good w)
  rw [one_mul] at e
  omega

set_option maxHeartbeats 660000 in
/-- The component through a chosen point costs at most the whole degree.
Equality keeps the entire scheme structure when the cut is Cohen--Macaulay. -/
theorem degree_component {k : Type u} [Field k] {X Z : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (i : Z ⟶ X)
    [IsClosedImmersion i] (x : Z)
    (d : ℕ) (dim : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (pure : ∀ C : irreducibleComponents Z, topologicalKrullDim C.val = (d : WithBot ℕ∞))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (amp : Scheme.Modules.IsAmple X H) :
    ∃ (P : X.IdealSheafData) (dP : topologicalKrullDim P.subscheme = (d : WithBot ℕ∞)),
      IsIntegral P.subscheme ∧ i x ∈ P.support ∧ (P.support : Set X) ⊆ Set.range i ∧
      selfIntersectionNumber k s P.subschemeι d dP.le H ≤ selfIntersectionNumber k s i d dim.le H ∧
      (IsCohenMacaulay Z → selfIntersectionNumber k s i d dim.le H ≤
        selfIntersectionNumber k s P.subschemeι d dP.le H → IsIntegral Z) := by
  classical
  let L : Fin d → X.Modules := fun _ => H
  letI : Nonempty Z := ⟨x⟩
  let F := (Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : F.IsCoherent := Stacks.Chow.isCoherent_pushforwardStructureSheaf i
  letI : Finite (TopDimIntegralSubscheme F) := finite_topDimIntegralSubscheme k s F
  letI := Fintype.ofFinite (TopDimIntegralSubscheme F)
  let deg (W : TopDimIntegralSubscheme F) := intersectionNumber k s W.val.subschemeι d
    (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme i dim W) L
  let m (W : TopDimIntegralSubscheme F) := Stacks.Chow.sheafMultiplicity F W.genericPt
  have mpos (W : TopDimIntegralSubscheme F) : 0 < m W := sheafMultiplicity_genericPt_pos k s F W

  have good (W : TopDimIntegralSubscheme F) : 0 < deg W := by
    have eq := W.property.2.2.trans
      ((congrArg (fun S : Set X => topologicalKrullDim S)
        (Stacks.Chow.supp_pushforwardStructureSheaf i)).trans
        ((topologicalKrullDim_range_eq i).trans dim))
    exact selfIntersectionNumber_pos k s W.val.subschemeι d eq H amp
  have mass : ∑ W : TopDimIntegralSubscheme F, m W * deg W =
      selfIntersectionNumber k s i d dim.le H := by
    have sum := intersectionNumber_eq_sum_topDimComponents k s i d dim L
    change intersectionNumber k s i d dim.le L = ∑ᶠ W : TopDimIntegralSubscheme F, m W * deg W at sum
    rw [finsum_eq_sum_of_fintype] at sum
    exact sum.symm
  let component (z : genericPoints Z) : TopDimIntegralSubscheme F := by
    let y := i z.val
    let P := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))
    letI : IsReduced P.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
    letI : IrreducibleSpace P.subscheme :=
      Subtype.irreducibleSpace (isIrreducible_singleton (x := y)).closure
    have imageEq : closure ({y} : Set X) = i '' (genericPoints.component z).val := by
      simpa only [Set.image_singleton, genericPoints.component, y] using
        i.isClosedEmbedding.closure_image_eq ({z.val} : Set Z)
    refine ⟨P, isIntegral_of_irreducibleSpace_of_isReduced _, ?_, ?_⟩
    · change (P.support : Set X) ⊆ _root_.SheafOfModules.supp
        ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z))
      rw [Stacks.Chow.supp_pushforwardStructureSheaf,
        show (P.support : Set X) = closure {y} from Scheme.IdealSheafData.coe_support_vanishingIdeal _,
        imageEq]
      exact Set.image_subset_range _ _
    · change topologicalKrullDim (closure ({y} : Set X)) =
        topologicalKrullDim (_root_.SheafOfModules.supp
          ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z)))
      rw [imageEq, Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq i, dim]
      exact ((i.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq _).symm.trans
        (pure (genericPoints.component z))
  have pointEq (z : genericPoints Z) : (component z).genericPt = i z.val :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure _

  let c₀ : irreducibleComponents Z := ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents _⟩
  let z₀ := genericPoints.ofComponent c₀
  let W := component z₀
  have hit : i x ∈ W.val.support := by
    have spec := ((genericPoints.isGenericPoint_ofComponent c₀).specializes
        (show x ∈ c₀.1 from mem_irreducibleComponent)).map i.continuous
    letI : IsIntegral W.val.subscheme := W.property.1
    have gen : W.genericPt ∈ W.val.support := (genericPoint W.val.subscheme).2
    rw [show W.genericPt = i z₀.val from pointEq _] at gen
    exact spec.mem_closed W.val.support.isClosed gen
  have incl : (W.val.support : Set X) ⊆ Set.range i :=
    W.property.2.1.trans (Stacks.Chow.supp_pushforwardStructureSheaf i).le
  have size : topologicalKrullDim W.val.subscheme = (d : WithBot ℕ∞) :=
    W.property.2.2.trans ((congrArg (fun S : Set X => topologicalKrullDim S)
      (Stacks.Chow.supp_pushforwardStructureSheaf i)).trans ((topologicalKrullDim_range_eq i).trans dim))
  obtain ⟨low,rigid⟩ := mass_rigid W m deg mpos good _ mass
  refine ⟨W.val,size,W.property.1,hit,incl,low,fun cm le => ?_⟩
  obtain ⟨singleton,mult⟩ := rigid le
  letI : Subsingleton (TopDimIntegralSubscheme F) := singleton
  have unique (a b : genericPoints Z) : a = b := by
    apply Subtype.ext
    apply i.isClosedEmbedding.injective
    exact (pointEq a).symm.trans ((congrArg (fun W : TopDimIntegralSubscheme F => W.genericPt)
      (Subsingleton.elim (component a) (component b))).trans (pointEq b))
  letI : IsReduced Z := (reduced_iff_genericPointLength_one
    ((isCohenMacaulay_iff_forall_hasPropertySk Z).1 cm 1)).2 (by
    intro z
    have e := mult (component z)
    change Stacks.Chow.sheafMultiplicity ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z))
      (component z).genericPt = 1 at e
    rw [pointEq, Stacks.Chow.sheafMultiplicity_pushforwardStructureSheaf i z,
      Stacks.Chow.componentMultiplicity_eq_length_stalk] at e
    have l : (Module.length (Z.presheaf.stalk z.val) (Z.presheaf.stalk z.val)).toNat = 1 := by
      exact_mod_cast e
    simpa using (ENat.toNat_eq_iff (by decide : (1 : ℕ) ≠ 0)).mp l)
  let c (x : Z) : irreducibleComponents Z :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents _⟩
  let t : Z := Classical.choice inferInstance
  have univ : (c t).val = Set.univ := Set.eq_univ_of_forall fun x => by
    have h : c x = c t := by
      simpa only [genericPoints.component_ofComponent] using congrArg genericPoints.component
        (unique (genericPoints.ofComponent (c x)) (genericPoints.ofComponent (c t)))
    rw [← h]
    exact mem_irreducibleComponent
  letI : IrreducibleSpace Z := (irreducibleSpace_def Z).2 (by
    change IsIrreducible (Set.univ : Set Z)
    rw [← univ]
    exact (c t).property.1)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end FanoThreefolds.PanelE.GenusSevenRecognition

end DegreeComponent

section CutDegree

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Slice

open PanelG.RegularCut

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {N a : ℕ}

noncomputable abbrev Space (k : Type u) [Field k] (N : ℕ) :=
  AlgebraicGeometry.Proj (polyGrading k N)

noncomputable abbrev power (j : Z ⟶ Space k N) [IsClosedImmersion j]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) :=
  intersectionNumber k (projToSpecCoeff k N) j d hd (fun _ => twistingSheaf (polyGrading k N) 1)

noncomputable def sumCut {m : ℕ} (I : (Space k N).IdealSheafData)
    (L : Fin m → polyGrading k N a) : (Space k N).IdealSheafData :=
  I ⊔ ⨆ i, equationIdeal (L i)

noncomputable abbrev stepIdeal (j : Z ⟶ Space k N) (l : polyGrading k N a) :=
  cutIdeal j ⟨a,l⟩


theorem le_ker_of_range [IsReduced X] (i : X ⟶ Y) [IsClosedImmersion i]
    (I : Y.IdealSheafData) (inc : Set.range i ⊆ (I.support : Set Y)) : I ≤ i.ker := by
  refine (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp (Closeds.closure_le.mpr inc)).trans ?_
  simpa only [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot,Closeds.coe_top,Set.image_univ] using
    (Scheme.IdealSheafData.map_vanishingIdeal i (⊤ : Closeds X)).symm.le

theorem le_ker_of_generic [IsIntegral X] (i : X ⟶ Y) [IsClosedImmersion i]
    (I : Y.IdealSheafData) (hit : i (genericPoint X) ∈ I.support) : I ≤ i.ker := by
  apply le_ker_of_range i
  rintro _ ⟨x,rfl⟩
  exact ((genericPoint_specializes x).map i.continuous).mem_closed I.support.isClosed hit

theorem same_power (i : X ⟶ Space k N) [IsClosedImmersion i]
    (j : Z ⟶ Space k N) [IsClosedImmersion j] (eq : j.ker = i.ker)
    {d : ℕ} (dim : topologicalKrullDim X = (d : WithBot ℕ∞))
    {m : ℕ} (hd : topologicalKrullDim Z = (m : WithBot ℕ∞)) :
    m = d ∧ power j m hd.le = power i d dim.le := by
  let f := IsClosedImmersion.lift j i eq.le
  letI : IsIso f := IsClosedImmersion.isIso_lift j i eq
  let e := asIso f
  have tr : e.hom ≫ j = i := IsClosedImmersion.lift_fac j i eq.le
  have h : topologicalKrullDim X = topologicalKrullDim Z :=
    IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph
  have md : m = d := by exact_mod_cast hd.symm.trans (h.symm.trans dim)
  subst m
  exact ⟨rfl,(PanelG.RegularCut.intersectionNumber_of_iso_over
    (projToSpecCoeff k N) j e i tr d hd.le dim.le _).symm⟩

theorem step_kernel (j : Z ⟶ Space k N) [IsClosedImmersion j] (l : polyGrading k N a) :
    ((stepIdeal j l).subschemeι ≫ j).ker = j.ker ⊔ equationIdeal l :=
  cutIdeal_comp_ker j ⟨a,l⟩

set_option maxHeartbeats 1700000 in
/-- A proper single equation cuts a pure scheme and multiplies its degree by
the degree of the form. No smoothness of the intervening scheme is needed. -/
theorem cut_degree (j : Z ⟶ Space k N) [IsClosedImmersion j] [IsIntegral Z]
    (l : polyGrading k N a) {d : ℕ} (h : topologicalKrullDim Z = ((d+1 : ℕ) : WithBot ℕ∞))
    [Nonempty (stepIdeal j l).subscheme] (proper : ¬ equationIdeal l ≤ j.ker) :
    let D := stepIdeal j l
    ∃ hd : topologicalKrullDim D.subscheme = (d : WithBot ℕ∞),
      (∀ C : irreducibleComponents D.subscheme, topologicalKrullDim C.val = (d : WithBot ℕ∞)) ∧
      (IsCohenMacaulay Z → IsCohenMacaulay D.subscheme) ∧
      power (D.subschemeι ≫ j) d hd.le = (a : ℤ) * power j (d+1) h.le := by
  intro D
  let f := j ≫ projToSpecCoeff k N
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  let F : Form k N := ⟨a,l⟩
  letI : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property (cutTwist j (F.1 : ℤ)) :=
    cutTwistInvertible j (F.1 : ℤ)
  have reg : IsRegularSection _ _ (cutSection j F) := by
    apply isRegularSection_of_eval_top_ne_zero
    intro zero
    have bot : D = ⊥ := by
      change zeroScheme Z (cutTwist j (F.1 : ℤ)) ((cutSection j F).eval (op ⊤)) = ⊥
      rw [zero]
      exact AlgebraicGeometry.zeroScheme_zero (X := Z) (cutTwist j (F.1 : ℤ))
    letI : IsIso D.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
      ((Scheme.IdealSheafData.ker_subschemeι D).trans bot)
    have eq : j.ker ⊔ equationIdeal l = j.ker :=
      (step_kernel j l).symm.trans (Scheme.Hom.ker_comp_of_isIso D.subschemeι j)
    exact proper (le_sup_right.trans_eq eq)
  letI cart : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z (cutTwist j (F.1 : ℤ))
      (cutSection j F)).2 reg
  have hd := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k f D cart h
  refine ⟨hd,?_,cartierCutCohenMacaulay D cart,?_⟩
  · exact fixedCartier_componentDimension f d (fun y =>
      (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Z f y).symm.trans h)
      D cart
  · exact (projectiveRegularCut_degree_step j F reg d h.le).choose_spec

end FanoThreefolds.PanelE.GenusSevenRecognition.Slice

end CutDegree

section DegreeRigidity

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Slice

open PanelG.RegularCut

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {N a : ℕ}

/-- The point of an irreducible component is given intrinsically by the
maximality of its integral closed subscheme in the scheme under study. -/
def Component (i : X ⟶ Space k N) [IsClosedImmersion i] (I : (Space k N).IdealSheafData) : Prop :=
  I ≤ i.ker ∧ ∀ (V : Scheme.{u}) (j : V ⟶ Space k N) [IsClosedImmersion j] [IsIntegral V],
    I ≤ j.ker → j.ker ≤ i.ker → j.ker = i.ker

theorem component_mass [IsIntegral X] (i : X ⟶ Space k N) [IsClosedImmersion i]
    (j : Z ⟶ Space k N) [IsClosedImmersion j]
    {d : ℕ} (dz : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (pure : ∀ C : irreducibleComponents Z, topologicalKrullDim C.val = (d : WithBot ℕ∞))
    (le : j.ker ≤ i.ker) :
    ∃ (P : (Space k N).IdealSheafData) (dp : topologicalKrullDim P.subscheme = (d : WithBot ℕ∞)),
      IsIntegral P.subscheme ∧ j.ker ≤ P.subschemeι.ker ∧ P.subschemeι.ker ≤ i.ker ∧
      power P.subschemeι d dp.le ≤ power j d dz.le ∧
      (IsCohenMacaulay Z → power j d dz.le ≤ power P.subschemeι d dp.le → IsIntegral Z) := by
  let a := IsClosedImmersion.lift j i le
  have tr : a ≫ j = i := IsClosedImmersion.lift_fac j i le
  have amp := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k N)
  obtain ⟨P,dp,intP,hit,inc,deg,rig⟩ := degree_component (projToSpecCoeff k N) j
    (a (genericPoint X)) d dz pure (twistingSheaf (polyGrading k N) 1) amp
  letI := intP
  refine ⟨P,dp,intP,le_ker_of_range _ _ ?_,?_,deg,rig⟩
  · rw [P.range_subschemeι]
    exact inc.trans j.range_subset_ker_support
  · rw [P.ker_subschemeι]
    apply le_ker_of_generic
    rw [← tr]
    exact hit

set_option maxHeartbeats 460000 in
private theorem head_cut {n : ℕ} (I : (Space k N).IdealSheafData) (L : Fin (n+1) → polyGrading k N a) :
    sumCut I L = sumCut (I ⊔ equationIdeal (L 0)) (fun i : Fin n => L i.succ) := by
  unfold sumCut
  refine le_antisymm (sup_le (le_sup_left.trans le_sup_left) (iSup_le ?_))
    (sup_le (sup_le le_sup_left ((le_iSup (fun t : Fin (n+1) => equationIdeal (L t)) 0).trans le_sup_right)) (iSup_le ?_))
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact le_sup_right.trans le_sup_left
    · exact (le_iSup (fun t : Fin n => equationIdeal (L t.succ)) b).trans le_sup_right
  · intro a
    exact (le_iSup (fun t => equationIdeal (L t)) a.succ).trans le_sup_right

set_option maxHeartbeats 850000 in
/-- Descend through a component at each equation. The dimension bound
forces each step to be Cartier. The degree inequality requires no regularity,
and in the equality case it propagates Cohen--Macaulayness and integrality. -/
theorem rigidity (i : X ⟶ Space k N) [IsClosedImmersion i] [IsIntegral X]
    (dx : topologicalKrullDim X = 3) (a : ℕ) (ha : 0 < a) (n : ℕ) :
    ∀ {Z : Scheme.{u}} (j : Z ⟶ Space k N) [IsClosedImmersion j] [IsIntegral Z]
      {d : ℕ} (dz : topologicalKrullDim Z = (d : WithBot ℕ∞)) (_ : 3+n ≤ d)
      (L : Fin n → polyGrading k N a), Component i (sumCut j.ker L) →
      d = 3+n ∧ power i 3 dx.le ≤ (a : ℤ) ^ n * power j d dz.le ∧
        (IsCohenMacaulay Z → (a : ℤ) ^ n * power j d dz.le ≤ power i 3 dx.le →
          sumCut j.ker L = i.ker) := by
  induction n with
  | zero =>
    intro Z j _ _ d dz _ L c
    have h : sumCut j.ker L = j.ker := by simp [sumCut]
    rw [h] at c ⊢
    have eq := c.2 Z j le_rfl c.1
    obtain ⟨r,t⟩ := same_power i j eq (d := 3) dx dz
    rw [pow_zero,one_mul]
    exact ⟨r,t.ge,fun _ _ => eq⟩
  | succ n ih =>
    intro Z j _ _ d dz bound L c
    cases d with
    | zero => omega
    | succ d =>
      rw [head_cut] at c ⊢
      let l := L 0
      let b : Fin n → polyGrading k N a := fun a => L a.succ
      by_cases inside : equationIdeal (L 0) ≤ j.ker
      · rw [sup_eq_left.mpr inside] at c
        have eq := (ih j dz (by omega) b c).1
        omega
      let D := stepIdeal j l
      let m := D.subschemeι ≫ j
      have ker : m.ker = j.ker ⊔ equationIdeal (L 0) := step_kernel j l
      rw [← ker] at c ⊢
      have le : m.ker ≤ i.ker := le_sup_left.trans c.1
      letI : Nonempty D.subscheme := ⟨IsClosedImmersion.lift m i le (genericPoint X)⟩
      obtain ⟨dd,pure,cm,pow⟩ := cut_degree j l dz inside
      obtain ⟨P,dp,ip,pinc,ix,deg,rig⟩ := component_mass i m dd pure le
      letI := ip
      have cp : Component i (sumCut P.subschemeι.ker b) := by
        refine ⟨sup_le ix (le_sup_right.trans c.1),?_⟩
        intro V v _ _ h₁ h₂
        exact c.2 _ v ((sup_le_sup_right pinc _).trans h₁) h₂
      obtain ⟨eq,ge,_⟩ := ih P.subschemeι dp (by omega) b cp
      have pow' : (a : ℤ) ^ n * power m d dd.le =
          (a : ℤ) ^ (n + 1) * power j (d+1) dz.le := by
        rw [pow_succ,mul_assoc]
        exact congrArg ((a : ℤ) ^ n * ·) pow
      have pos : 0 < (a : ℤ) ^ n := pow_pos (by exact_mod_cast ha) _
      refine ⟨by omega,(ge.trans (mul_le_mul_of_nonneg_left deg pos.le)).trans_eq pow',?_⟩
      intro cz upper
      have low := pow'.le.trans upper
      letI : IsIntegral D.subscheme := rig (cm cz)
        (le_of_mul_le_mul_left (low.trans ge) pos)
      exact (ih m dd (by omega) b c).2.2 (cm cz) low

end FanoThreefolds.PanelE.GenusSevenRecognition.Slice

end DegreeRigidity

section Minimal

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Slice
open LowGenus GenusBound.Projection GenusBound.Point
open PanelG.RegularCut

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {N m : ℕ}

/-- A minimal homogeneous prime suffices for the comparison with components,
including for a subsystem of the equations of the image. -/
theorem component_of_minimal [IsIntegral X]
    (i : X ⟶ Space k N) [IsClosedImmersion i]
    (F : Fin m → polyGrading k N 2)
    (min : (i (genericPoint X)).asHomogeneousIdeal.toIdeal ∈
      (Ideal.span (Set.range fun a => (F a).val)).minimalPrimes)
    (f : Z ⟶ Space k N) [IsClosedImmersion f] [IsIntegral Z]
    (eqs : ∀ a, equationIdeal (F a) ≤ f.ker) (inc : f.ker ≤ i.ker) :
    f.ker = i.ker := by
  let a := IsClosedImmersion.lift f i inc
  have fac : a ≫ f = i := IsClosedImmersion.lift_fac f i inc
  let η := i (genericPoint X)
  let ζ := f (genericPoint Z)
  have spec : ζ ⤳ η := by
    have h := (genericPoint_specializes (a (genericPoint X))).map f.continuous
    change ζ ⤳ (a ≫ f) (genericPoint X) at h
    rw [fac] at h
    exact h
  have le : ζ.asHomogeneousIdeal.toIdeal ≤ η.asHomogeneousIdeal.toIdeal :=
    (ProjectiveSpectrum.le_iff_mem_closure _ ζ η).mpr spec.mem_closure
  have lower : η.asHomogeneousIdeal.toIdeal ≤ ζ.asHomogeneousIdeal.toIdeal := by
    refine min.2 ?_ le
    refine ⟨ζ.isPrime,Ideal.span_le.mpr ?_⟩
    rintro _ ⟨r,rfl⟩
    exact mem_imagePrime_of_equation f 2 (F r) (eqs r) (genericPoint Z)
  exact le_antisymm inc (le_ker_of_generic f i.ker
    (i.range_subset_ker_support (in_image_of_prime_le i ζ lower)))

end FanoThreefolds.PanelE.GenusSevenRecognition.Slice

end Minimal
