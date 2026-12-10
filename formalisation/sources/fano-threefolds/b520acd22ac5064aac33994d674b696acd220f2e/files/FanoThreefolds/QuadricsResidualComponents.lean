import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.QuadricsLinearSystem
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardClosedSubscheme

/-!
# Residual members and the degree-one equality case

Finite avoidance, multiplicities and restriction of sections on the original scheme.
-/

section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- A linear system without fixed surfaces has a nonzero member simultaneously
avoiding any prescribed finite collection of integral surfaces. -/
theorem residualSection_avoids_finite_surfaces {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k))
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (hasSection : ∃ b : Γ(M, ⊤), b ≠ 0)
    (free : ∀ P : X.IdealSheafData, IsIntegral P.subscheme →
      topologicalKrullDim P.subscheme = 2 → ∃ t : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M t ≠ 0)
    (S : Set X.IdealSheafData) (finite : S.Finite)
    (surfaces : ∀ P ∈ S, IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2) :
    ∃ a : Γ(M, ⊤), a ≠ 0 ∧ ∀ P ∈ S, pullbackGlobalSections P.subschemeι M a ≠ 0 := by
  classical
  letI : Finite S := finite.to_subtype
  let y (j : S) : X := by
    letI : IsIntegral j.val.subscheme := (surfaces j.val j.property).1
    exact j.val.subschemeι (genericPoint j.val.subscheme)
  let T := insert (genericPoint X) (Set.range y)
  obtain ⟨a, ha⟩ := exists_section_detecting_fixed_points s M T ((Set.finite_range y).insert _)
  have detect (x : X) (hx : x ∈ T) (b : Γ(M, ⊤))
      (hb : x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M b) :
      x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M a := by
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hb ⊢
    exact fun h => hb ((ha x hx).mp h b)
  obtain ⟨b, hb⟩ := hasSection
  have hη := detect _ (Set.mem_insert ..) b (fixedGeneric_nonvanishing M b hb)
  refine ⟨a, ?_, ?_⟩
  · rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hη
    intro eq
    exact hη (by rw [eq, map_zero]; exact Submodule.zero_mem _)
  · intro P hP
    letI : IsIntegral P.subscheme := (surfaces P hP).1
    obtain ⟨v, hv⟩ := free P (surfaces P hP).1 (surfaces P hP).2
    apply fixedRestriction_ne_zero_of_generic P M a
    exact detect (y ⟨P,hP⟩) (Set.mem_insert_of_mem _ ⟨⟨P,hP⟩,rfl⟩) v
      (fixedPrime_nonvanishing P M v hv)

/-- If the number of sections exceeds the ample cube by at least two, the
residual member can be chosen so that *every* integral surface it contains
has restriction rank at least two. Further finitely many surfaces can be
avoided on the original scheme at the same time. -/
theorem residualSection_highRankComponents {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (r : ℕ) (hr : 0 < r)
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H < (r : ℤ))
    (rank : r < Module.finrank k (globalSectionsOverField k s H))
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (f : M ⟶ H)
    (onto : Function.Surjective (f.app ⊤)) (hasSection : ∃ b : Γ(M, ⊤), b ≠ 0)
    (free : ∀ P : X.IdealSheafData, IsIntegral P.subscheme →
      topologicalKrullDim P.subscheme = 2 → ∃ t : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M t ≠ 0)
    (S : Set X.IdealSheafData) (finite : S.Finite)
    (surfaces : ∀ P ∈ S, IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2) :
    ∃ a : Γ(M, ⊤), a ≠ 0 ∧ (∀ P ∈ S, pullbackGlobalSections P.subschemeι M a ≠ 0) ∧
      ∀ P : X.IdealSheafData, IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
        (P.support : Set X) ⊆ (zeroScheme X M a).support →
        2 ≤ Module.finrank k (LinearMap.range (recognitionRestriction s M P.subschemeι)) := by
  classical
  let bad : Set X.IdealSheafData := {P | IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2 ∧
    Module.finrank k (LinearMap.range (recognitionRestriction s H P.subschemeι)) ≤ 1}
  have badFinite : bad.Finite := finite_lowRank_integralSurfaces s hd H ample r hr cube rank
  obtain ⟨a, ha, avoids⟩ := residualSection_avoids_finite_surfaces s M hasSection free
    (S ∪ bad) (finite.union badFinite) (by
      rintro P (h | h)
      · exact surfaces P h
      · exact ⟨h.1, h.2.1⟩)
  refine ⟨a, ha, fun P h => avoids P (Or.inl h), ?_⟩
  intro P hint dim inc
  letI : IsIntegral P.subscheme := hint
  by_contra no
  have low : Module.finrank k (LinearMap.range (recognitionRestriction s H P.subschemeι)) ≤ 1 :=
    (fixedRank_le_residualRank s P.subschemeι M H f onto).trans (by omega)
  have hp := fixedPrime_nonvanishing P M a (avoids P (Or.inr ⟨hint,dim,low⟩))
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M a _).mp hp
  apply inc
  rw [← P.range_subschemeι]
  exact Set.mem_range_self _

end FanoThreefolds
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds

/-- An equidimensional Cohen--Macaulay closed subscheme of mixed degree one
is integral if every reduced component has positive mixed degree. Generic
multiplicities retain the actual scheme structure, also for a non-ample entry
of the mixed intersection. -/
theorem integral_of_positive_component_intersections_of_intersection_one {k : Type u} [Field k]
    {X Z : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] (i : Z ⟶ X)
    [IsClosedImmersion i] [Nonempty Z] (cm : IsCohenMacaulay Z)
    (d : ℕ) (dim : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (pure : ∀ C : irreducibleComponents Z, topologicalKrullDim C.val = (d : WithBot ℕ∞))
    (L : Fin d → X.Modules) [∀ j, Stacks.Ample.IsInvertibleModule X (L j)]
    (each : ∀ W : TopDimIntegralSubscheme
        ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z)),
      0 < intersectionNumber k s W.val.subschemeι d
        (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme i dim W) L)
    (total : intersectionNumber k s i d dim.le L = 1) : IsIntegral Z := by
  classical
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
  have pos (W : TopDimIntegralSubscheme F) : 0 < m W * deg W := mul_pos (mpos W) (each W)
  have mass : ∑ W : TopDimIntegralSubscheme F, m W * deg W = 1 := by
    have sum := intersectionNumber_eq_sum_topDimComponents k s i d dim L
    change intersectionNumber k s i d dim.le L = ∑ᶠ W : TopDimIntegralSubscheme F, m W * deg W at sum
    rw [finsum_eq_sum_of_fintype] at sum
    exact sum.symm.trans total
  have le : (Fintype.card (TopDimIntegralSubscheme F) : ℤ) ≤ 1 := by
    calc
      _ = ∑ _W : TopDimIntegralSubscheme F, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun W _ => (show 1 ≤ m W * deg W by have := pos W; omega)
      _ = _ := mass
  letI : Subsingleton (TopDimIntegralSubscheme F) :=
    Fintype.card_le_one_iff_subsingleton.mp (by exact_mod_cast le)
  have mult (W : TopDimIntegralSubscheme F) : m W = 1 := by
    have hle : m W * deg W ≤ 1 := by
      rw [← mass]
      exact Finset.single_le_sum (fun a _ => (pos a).le) (Finset.mem_univ W)
    have hm := mpos W
    have hd : 0 < deg W := each W
    nlinarith [mul_nonneg hm.le (show 0 ≤ deg W - 1 by omega)]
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

end FanoThreefolds
end

section
open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- Restricting an invertible sheaf to the zero scheme of one of its nonzero
sections on a proper integral variety loses at most one independent section. -/
theorem residualSections_le_restriction_add_one {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (a : Γ(M, ⊤)) (ha : a ≠ 0) :
    let D := zeroScheme X M a
    Module.finrank k (globalSectionsOverField k s M) ≤
      Module.finrank k (globalSectionsOverField k (D.subschemeι ≫ s)
        ((Scheme.Modules.pullback D.subschemeι).obj M)) + 1 := by
  let t := Stacks.SheafOfModules.sectionsOfTop M a
  have ht : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  let D := zeroScheme X M (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj M
  let O := SheafOfModules.unit X.ringCatSheaf
  let g : M ⟶ (Scheme.Modules.pushforward i).obj G := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  have reg := isRegularSection_of_eval_top_ne_zero M t (ht.trans_ne ha)
  obtain ⟨_, hexact⟩ := shortExact_zeroScheme_of_isRegularSection X M t reg
  obtain ⟨_, injective, exact', _, _⟩ := exists_cohomologyOverField_longExactSequence k s hexact
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s M
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i M
  letI : G.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ s) G
  letI : ((Scheme.Modules.pushforward i).obj G).IsCoherent := isCoherent_pushforward_of_isClosedImmersion i G
  letI := finiteDimensional_cohomologyOverField_of_isProper k s M 0
  letI := finiteDimensional_cohomologyOverField_of_isProper k s ((Scheme.Modules.pushforward i).obj G) 0
  let b : cohomologyOverField k s O 0 →ₗ[k] cohomologyOverField k s M 0 :=
    (cohomologyOverFieldMap k s (M.unitHomEquiv.symm t) 0).hom
  let c : cohomologyOverField k s M 0 →ₗ[k] cohomologyOverField k s ((Scheme.Modules.pushforward i).obj G) 0 :=
    (cohomologyOverFieldMap k s g 0).hom
  have handle : LinearMap.ker c = LinearMap.range b := LinearMap.exact_iff.mp (exact' 0)
  have hb : Function.Injective b := injective
  have bounded := Submodule.finrank_le (LinearMap.range c)
  have eq := c.finrank_range_add_finrank_ker
  have konst : Module.finrank k (cohomologyOverField k s O 0) = 1 := recognitionConstantRank s
  rw [handle, LinearMap.finrank_range_of_inj hb, konst] at eq
  have result : Module.finrank k (globalSectionsOverField k s M) ≤
      Module.finrank k (globalSectionsOverField k (i ≫ s) G) + 1 := by
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField,
      finrank_cohomologyOverField_pushforward_of_isClosedImmersion]
    omega
  let bound (x : Γ(M, ⊤)) : Prop :=
    let E := zeroScheme X M x
    Module.finrank k (globalSectionsOverField k s M) ≤
      Module.finrank k (globalSectionsOverField k (E.subschemeι ≫ s)
        ((Scheme.Modules.pullback E.subschemeι).obj M)) + 1
  exact (congrArg bound ht).mp result

/-- The actual space of sections of a degree-one invertible sheaf on a proper
integral curve has dimension at most two, including for a singular curve. -/
theorem residualCurve_sections_le_two_of_degree_le_one {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} [IsIntegral C] (s : C ⟶ Spec (.of k)) [IsProper s]
    (dim : topologicalKrullDim C ≤ 1) (M : C.Modules) [Stacks.Ample.IsInvertibleModule C M]
    (degree : invertibleCurveDegree k s dim M ≤ 1) :
    Module.finrank k (globalSectionsOverField k s M) ≤ 2 := by
  by_contra bad
  have pos : 0 < Module.finrank k (globalSectionsOverField k s M) := by omega
  letI : Nontrivial (globalSectionsOverField k s M) := Module.nontrivial_of_finrank_pos (R := k) pos
  obtain ⟨a, ha⟩ := exists_ne (0 : globalSectionsOverField k s M)
  let t := Stacks.SheafOfModules.sectionsOfTop M (a : Γ(M, ⊤))
  have ht : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  have rank := residualSections_le_restriction_add_one s M (a : Γ(M, ⊤)) ha
  have eq := invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme k s dim M t
    (ht.trans_ne ha) (forall_finiteDimensional_cohomologyOverField_unit k s)
  rw [ht] at eq
  dsimp only at rank
  rw [finrank_globalSectionsOverField k ((zeroScheme C M a).subschemeι ≫ s)
    ((Scheme.Modules.pullback (zeroScheme C M a).subschemeι).obj M)] at rank
  omega

end FanoThreefolds
end
