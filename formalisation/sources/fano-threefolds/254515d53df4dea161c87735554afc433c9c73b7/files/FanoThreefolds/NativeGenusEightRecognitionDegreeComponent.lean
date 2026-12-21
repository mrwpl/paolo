import FanoThreefolds.DegreeOneRegularPairCartier

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace FanoThreefolds.PanelE.GenusEightRecognition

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

end FanoThreefolds.PanelE.GenusEightRecognition
