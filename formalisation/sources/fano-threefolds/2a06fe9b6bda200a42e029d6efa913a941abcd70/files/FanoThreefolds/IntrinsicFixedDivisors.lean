import FanoThreefolds.GenerationSectionCurves
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import FanoThreefolds.FixedProposal
import FanoThreefolds.GenerationMembers
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Components
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
import StacksFrontier.AlgebraicGeometry.IdealOfClosedSubscheme.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafSum
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.NonvanishingSections.TensorRestriction
import StacksFrontier.AlgebraicGeometry.Modules.SectionsLeftExact
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Difference
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumPullback
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.Divisors.PrimeDivisorStalk

section


open AlgebraicGeometry CategoryTheory MonoidalCategory
universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance fixedNumericsMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private abbrev Pic (X : Scheme.{u}) := Stacks.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf

/-- The actual anticanonical tensor-square isomorphism gives the canonical
representative required by the parity theorem, for any decomposition [H]=b+m. -/
theorem fixedIntersection_even {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H)) (b m : Pic X)
    (split : b + m = X.picardClass H hH) :
    Even (picardIntersection k s (𝟙 X) 3 hd.le ![b, m, X.picardClass H hH]) := by
  let W := canonicalBundle s
  letI : MMP.Mori.IsVariety k s := hX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI wI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ W).2
      (Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3)
  let T := Stacks.SheafOfModules.schemeTensor X H H
  let tI := Stacks.SheafOfModules.isInvertible_schemeTensor X H H hH hH
  let ev : sheafDual W ⊗ W ≅ 𝟙_ X.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 W)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 W)
  have neg := Stacks.SheafOfModules.picardClass_eq_neg_of_isTrivial_tensorSheaf X T W tI wI
    (Stacks.SheafOfModules.isInvertible_schemeTensor X T W tI wI) ⟨whiskerRightIso sq.some.symm W ≪≫ ev⟩
  let h := X.picardClass H hH
  have classEq : X.picardClass W wI = -(∑ i : Fin 3, ![b, m, h] i) := by
    change X.picardClass W wI = -(b + (m + (h + 0)))
    rw [add_zero, ← add_assoc, split]
    exact neg.trans (congrArg Neg.neg (Stacks.SheafOfModules.picardClass_schemeTensor X H H hH hH))
  apply even_picardIntersection_of_neg_sum_canonical s hd
  exact ⟨(nonempty_picardRep_picardClass_iso W wI).some.symm ≪≫
    eqToIso (congrArg picardRep classEq)⟩

private theorem add0 {G : Type*} [AddCommGroup G] (p : MultilinearMap ℤ (fun _ : Fin 3 => G) ℤ)
    (a b c d : G) : p ![a + b, c, d] = p ![a, c, d] + p ![b, c, d] := by
  classical
  have eq (x : G) : Function.update ![a,c,d] 0 x = ![x,c,d] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [eq] using p.map_update_add ![a,c,d] 0 a b

private theorem add1 {G : Type*} [AddCommGroup G] (p : MultilinearMap ℤ (fun _ : Fin 3 => G) ℤ)
    (a b c d : G) : p ![a, b + c, d] = p ![a,b,d] + p ![a,c,d] := by
  classical
  have eq (x : G) : Function.update ![a,b,d] 1 x = ![a,x,d] := by
    funext i
    fin_cases i <;> simp [Function.update]
  simpa only [eq] using p.map_update_add ![a,b,d] 1 b c

/-- If H=B+M has cube three, strict positivity of H²B, HBM and HM²
contradicts the parity forced by the intrinsic anticanonical square. -/
theorem fixedIntersection_obstruction {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) (b m : Pic X)
    (split : b + m = X.picardClass H hH) :
    let h := X.picardClass H hH
    let p := picardIntersection k s (𝟙 X) 3 hd.le
    0 < p ![b,h,h] → 0 < p ![b,m,h] → 0 < p ![m,m,h] → False := by
  intro h p posB mixed posM
  have three : p ![h,h,h] = 3 := by
    have f : (![h,h,h] : Fin 3 → Pic X) = fun _ => h := by funext i; fin_cases i <;> rfl
    rw [f]
    exact (picardIntersection_picardClass k s (𝟙 X) 3 hd.le (fun _ => H)).trans cube
  have a := add0 p b m h h
  have c := add1 p m b m h
  have swap : p ![m,b,h] = p ![b,m,h] := by
    let q : Fin 3 → Pic X := ![b,m,h]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have e : (fun j => q (σ j)) = ![m,b,h] := by
      funext j
      fin_cases j <;> simp [q, σ, Equiv.swap_apply_def]
    have perm := intersectionNumber_comp_perm k s (𝟙 X) 3 hd.le (fun j => picardRep (q j)) σ
    change picardIntersection k s (𝟙 X) 3 hd.le (fun j => q (σ j)) =
      picardIntersection k s (𝟙 X) 3 hd.le q at perm
    rw [e] at perm
    exact perm
  rw [show b + m = h from split] at a c
  obtain ⟨n, hn⟩ := fixedIntersection_even s hd H sq b m split
  change p ![b,m,h] = n + n at hn
  omega

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- On an integral scheme a nonzero section of a line bundle is nonvanishing
in the fibre at the generic point. -/
theorem fixedGeneric_nonvanishing {X : Scheme.{u}} [IsIntegral X]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (v : Γ(M, ⊤)) (hv : v ≠ 0) :
    genericPoint X ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M v := by
  let t := Stacks.SheafOfModules.sectionsOfTop M v
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top M v
  have reg := isRegularSection_of_eval_top_ne_zero M t (ht ▸ hv)
  have eff := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M t).2 reg
  rw [ht] at eff
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M v (genericPoint X)).mpr
    (genericPoint_notMem_supportSet_of_isEffectiveCartierDivisor eff)

/-- A section nonzero on a reduced integral surface avoids its generic point
in the original scheme. -/
theorem fixedPrime_nonvanishing {X : Scheme.{u}} (P : X.IdealSheafData)
    [IsIntegral P.subscheme] (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (v : Γ(M, ⊤)) (hv : pullbackGlobalSections P.subschemeι M v ≠ 0) :
    P.subschemeι (genericPoint P.subscheme) ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M v := by
  let N := (Scheme.Modules.pullback P.subschemeι).obj M
  letI : Stacks.Ample.IsInvertibleModule P.subscheme N := isInvertible_pullbackObj _ _
  have h := fixedGeneric_nonvanishing N (pullbackGlobalSections P.subschemeι M v) hv
  rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections] at h
  exact h

/-- The reduced closure in X of a generic point of any effective Cartier divisor
is an integral surface. This uses purity even if the divisor is nonreduced. -/
theorem fixedCartier_genericSurface {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (hd : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) (eff : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (z : D.subscheme) (hz : z ∈ genericPoints D.subscheme) :
    let P := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({D.subschemeι z} : Set X))
    IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2 := by
  intro P
  let y := D.subschemeι z
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsReduced P.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  letI : IrreducibleSpace P.subscheme := Subtype.irreducibleSpace (isIrreducible_singleton (x := y)).closure
  have localDim : ringKrullDim (X.presheaf.stalk y) = 1 :=
    ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor D eff z
      ⟨genericPoints.component ⟨z,hz⟩, genericPoints.isGenericPoint ⟨z,hz⟩⟩
  have d := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X s y
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s y, hd,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k X s y, localDim] at d
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _,
    ENat.WithBot.add_one_cancel.mp (show topologicalKrullDim (closure ({y} : Set X)) + 1 =
      (2 : WithBot ℕ∞) + 1 from d.symm)⟩

/-- On a smooth proper integral threefold, a system with no fixed integral
surface contains a nonzero section regular on any prescribed Cartier divisor.
Both sections live on the original scheme; the divisor may be nonreduced. -/
theorem fixedCartier_regularSection {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}}
    [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (hasSection : ∃ b : Γ(M, ⊤), b ≠ 0)
    (free : ∀ P : X.IdealSheafData, IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
      ∃ t : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M t ≠ 0)
    (D : X.IdealSheafData) (eff : Stacks.Divisors.IsEffectiveCartierDivisor D) :
    let N := (Scheme.Modules.pullback D.subschemeι).obj M
    ∃ v : Γ(M, ⊤), v ≠ 0 ∧ IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2
      (Stacks.SheafOfModules.sectionsOfTop N (pullbackGlobalSections D.subschemeι M v)) := by
  classical
  intro N
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace D.subschemeι
  letI : IsNoetherian D.subscheme := ⟨⟩
  letI : Stacks.Ample.IsInvertibleModule D.subscheme N := isInvertible_pullbackObj _ _
  let T := insert (genericPoint X) (D.subschemeι '' Stacks.Divisors.schemeAssociatedPoints D.subscheme)
  have fin : T.Finite := ((Stacks.Divisors.finite_schemeAssociatedPoints D.subscheme).image _).insert _
  obtain ⟨v, choose⟩ := exists_section_detecting_fixed_points s M T fin
  have detect (x : X) (hx : x ∈ T) (b : Γ(M, ⊤))
      (hb : x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M b) :
      x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M v := by
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hb ⊢
    exact fun h => hb ((choose x hx).mp h b)
  obtain ⟨b, hb⟩ := hasSection
  have nonzero := detect _ (Set.mem_insert ..) b (fixedGeneric_nonvanishing M b hb)
  refine ⟨v, ?_, ?_⟩
  · rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at nonzero
    intro eq
    exact nonzero (by rw [eq, map_zero]; exact Submodule.zero_mem _)
  · apply (Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul N _).2
    intro z hz
    have hz' := hz
    rw [generationMemberAssociated s D eff] at hz'
    let y := D.subschemeι z
    let P := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))
    obtain ⟨hint, dim⟩ := fixedCartier_genericSurface s hd D eff z hz'
    letI : IsIntegral P.subscheme := hint
    obtain ⟨c, hc⟩ := free P hint dim
    have hy : P.subschemeι (genericPoint P.subscheme) = y :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure y
    have avoids := fixedPrime_nonvanishing P M c hc
    rw [hy] at avoids
    have here := detect y (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩) c avoids
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top N (pullbackGlobalSections D.subschemeι M v),
      ← Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff D.subscheme N _ z,
      Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact here

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] recognitionDivisorInvertible

/-- Cutting a locally equidimensional finite-type scheme by a Cartier divisor
reduces every component dimension by one, without a reducedness premise. -/
theorem fixedCartier_componentDimension {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (n : ℕ)
    (d : ∀ x, topologicalKrullDimAt X x = ((n+1 : ℕ) : WithBot ℕ∞))
    (D : X.IdealSheafData) (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (W : irreducibleComponents D.subscheme) : topologicalKrullDim W.1 = (n : WithBot ℕ∞) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  let η := (genericPoints.ofComponent W).1
  let i := D.subschemeι
  letI : Algebra k (X.residueField (i η)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫ X.Γevaluation (i η)).hom.toAlgebra
  letI : Algebra k (D.subscheme.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ s).appTop ≫ D.subscheme.Γevaluation η).hom.toAlgebra
  have stalk : ringKrullDim (X.presheaf.stalk (i η)) = 1 :=
    ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor D cart η
      ⟨W, genericPoints.isGenericPoint_ofComponent W⟩
  have formula := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X s (i η)
  rw [d, stalk] at formula
  rw [← (genericPoints.isGenericPoint_ofComponent W).def,
    topologicalKrullDim_closure_singleton_eq_trdeg k D.subscheme (i ≫ s) η,
    ← trdeg_residueField_of_surjectiveOnStalks k s i η]
  apply ENat.WithBot.add_one_cancel.mp
  simpa only [Nat.cast_add, Nat.cast_one] using formula.symm

/-- A nonempty intersection of two successive effective Cartier divisors on an
integral threefold has dimension one, including when either cut is nonreduced. -/
theorem fixedCartier_pairDimension {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsIntegral X]
    (hd : topologicalKrullDim X = 3) (D : X.IdealSheafData)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (C : D.subscheme.IdealSheafData) (cut : Stacks.Divisors.IsEffectiveCartierDivisor C)
    [Nonempty C.subscheme] : topologicalKrullDim C.subscheme = 1 := by
  let f := D.subschemeι ≫ s
  letI : LocallyOfFiniteType D.subschemeι := @instLocallyOfFiniteTypeOfIsClosedImmersion _ _
    D.subschemeι (IsClosedImmersion.instSubschemeι D)
  letI : LocallyOfFiniteType C.subschemeι := @instLocallyOfFiniteTypeOfIsClosedImmersion _ _
    C.subschemeι (IsClosedImmersion.instSubschemeι C)
  letI : LocallyOfFiniteType f := locallyOfFiniteType_comp D.subschemeι s
  letI : LocallyOfFiniteType (C.subschemeι ≫ f) := locallyOfFiniteType_comp C.subschemeι f
  have dD (x : D.subscheme) : topologicalKrullDimAt D.subscheme x = 2 := by
    obtain ⟨W,hW,_,eqn⟩ := exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt
      k D.subscheme f x
    exact eqn.symm.trans (fixedCartier_componentDimension s 2
      (fun y => (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s y).symm.trans hd)
      D cart ⟨W,hW⟩)
  have dC (x : C.subscheme) : topologicalKrullDimAt C.subscheme x = 1 := by
    obtain ⟨W,hW,_,eqn⟩ := exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt
      k C.subscheme (C.subschemeι ≫ f) x
    exact eqn.symm.trans (fixedCartier_componentDimension f 1 dD C cut ⟨W,hW⟩)
  rw [topologicalKrullDim_eq_iSup_localKrullDim]
  simp_rw [← topologicalKrullDimAt_eq_localKrullDim, dC]
  simp

/-- An everywhere nonvanishing section would trivialize the line bundle, and a
proper integral variety over an algebraically closed field has scalar constants. -/
theorem fixedRestrictedZero_nonempty_of_rank {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (rank : 2 ≤ Module.finrank k (globalSectionsOverField k s M)) (v : Γ(M, ⊤)) (hv : v ≠ 0) :
    ((zeroScheme X M v).support : Set X).Nonempty := by
  let t := Stacks.SheafOfModules.sectionsOfTop M v
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top M v
  by_contra! empty
  have z : (zeroScheme X M (t.eval (op ⊤))).supportSet = ∅ := by
    rw [ht]
    exact empty
  obtain ⟨e⟩ := nonempty_unit_iso_of_supportSet_zeroScheme_eq_empty M t (ht ▸ hv) z
  have one := recognitionConstantRank s
  have eqn := finrank_cohomologyOverField_eq_of_iso k s e 0
  rw [finrank_globalSectionsOverField] at rank
  omega

/-- On a Cartier divisor of a smooth scheme, a global section restricts regularly
provided it avoids the generic points of the divisor's components. -/
theorem fixedRegularPullback_of_avoids_generic {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [Smooth s] (D : X.IdealSheafData)
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (v : Γ(M, ⊤))
    (avoid : ∀ x ∈ genericPoints D.subscheme, D.subschemeι x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M v) :
    IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2
      (Stacks.SheafOfModules.sectionsOfTop ((Scheme.Modules.pullback D.subschemeι).obj M)
        (pullbackGlobalSections D.subschemeι M v)) := by
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj M
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace i
  letI : IsNoetherian D.subscheme := ⟨⟩
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i M
  apply (Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul G _).2
  intro x hx
  rw [generationMemberAssociated s D cart] at hx
  rw [Stacks.SheafOfModules.sectionsOfTop_eval_top,
    ← Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff D.subscheme G _ x,
    Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
  exact avoid x hx

private theorem firstSlice {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (hd : topologicalKrullDim X = 3) (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (dD : topologicalKrullDim D.subscheme = 2) (L : Fin 3 → X.Modules)
    [hL : ∀ j, Stacks.Ample.IsInvertibleModule X (L j)]
    (e : L 0 ≅ Stacks.Divisors.divisorSheaf D) :
    picardIntersection k s (𝟙 X) 3 hd.le (fun j => X.picardClass (L j) (hL j)) =
      intersectionNumber k s D.subschemeι 2 dD.le (fun j => L j.succ) := by
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 hd.le L D dD.le
    (((Scheme.Modules.pullbackId X).app _) ≪≫ e)
  exact (picardIntersection_picardClass k s (𝟙 X) 3 hd.le L).trans (by simpa only [Category.comp_id] using cut)

/-- A nonempty effective Cartier factor has positive intersection with two copies of H. -/
theorem fixedDivisor_ampleSquare_positive {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H] (ample : Scheme.Modules.IsAmple X H)
    (B : X.IdealSheafData) [b : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (nonempty : (B.support : Set X).Nonempty) :
    0 < picardIntersection k s (𝟙 X) 3 hd.le
      ![Stacks.Divisors.picardClass B, X.picardClass H hH, X.picardClass H hH] := by
  letI : Nonempty B.subscheme := ⟨⟨_,nonempty.choose_spec⟩⟩
  have dim := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s B b (d := 2) hd
  let L : Fin 3 → X.Modules := ![Stacks.Divisors.divisorSheaf B, H, H]
  letI hL (j : Fin 3) : Stacks.Ample.IsInvertibleModule X (L j) := by
    fin_cases j <;> dsimp [L] <;> infer_instance
  have eqn := firstSlice s hd B dim L (Iso.refl _)
  have e : (fun j => X.picardClass (L j) (hL j)) =
      ![Stacks.Divisors.picardClass B, X.picardClass H hH, X.picardClass H hH] := by
    funext j; fin_cases j <;> rfl
  rw [← e, eqn]
  apply intersectionNumber_pos k s B.subschemeι 2 dim
  intro j; fin_cases j <;> exact ample

/-- A nonempty proper intersection with an effective Cartier factor has positive H degree.
The potentially reducible or nonreduced first member stays on its full scheme structure. -/
theorem fixedIntersection_positive_of_regular_restriction {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H] (ample : Scheme.Modules.IsAmple X H)
    (B : X.IdealSheafData) [b : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (M : X.Modules) [hM : Stacks.Ample.IsInvertibleModule X M] (v : Γ(M, ⊤))
    (reg : IsRegularSection B.subscheme.sheaf.obj B.subscheme.ringCatSheaf.2
      (Stacks.SheafOfModules.sectionsOfTop ((Scheme.Modules.pullback B.subschemeι).obj M)
        (pullbackGlobalSections B.subschemeι M v)))
    (meet : ((B.support : Set X) ∩ (zeroScheme X M v).support).Nonempty) :
    0 < picardIntersection k s (𝟙 X) 3 hd.le
      ![Stacks.Divisors.picardClass B, X.picardClass M hM, X.picardClass H hH] := by
  let i := B.subschemeι
  let G := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule B.subscheme G := isInvertible_pullbackObj i M
  let a := pullbackGlobalSections i M v
  let t := Stacks.SheafOfModules.sectionsOfTop G a
  let C := zeroScheme B.subscheme G (t.eval (op ⊤))
  have hC : C = (zeroScheme X M v).comap i := by
    dsimp only [C, t]
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i M v
  letI c : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection B.subscheme G t).2 reg
  obtain ⟨x,hxB,hxV⟩ := meet
  let y : B.subscheme := ⟨x,hxB⟩
  have hy : y ∈ (C.support : Set B.subscheme) := by
    rw [hC, Scheme.IdealSheafData.support_comap]
    exact hxV
  letI : Nonempty C.subscheme := ⟨⟨y,hy⟩⟩
  letI : Nonempty B.subscheme := ⟨y⟩
  have dimB := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s B b (d := 2) hd
  have dimC := fixedCartier_pairDimension s hd B b C c
  let L : Fin 3 → X.Modules := ![Stacks.Divisors.divisorSheaf B, M, H]
  letI hL (j : Fin 3) : Stacks.Ample.IsInvertibleModule X (L j) := by
    fin_cases j <;> dsimp [L] <;> infer_instance
  have eqn := firstSlice s hd B dimB L (Iso.refl _)
  have eqc : (fun j => X.picardClass (L j) (hL j)) =
      ![Stacks.Divisors.picardClass B, X.picardClass M hM, X.picardClass H hH] := by
    funext j; fin_cases j <;> rfl
  have second := intersectionNumber_eq_of_isEffectiveCartierDivisor k s i 1 dimB.le
    (fun j : Fin 2 => L j.succ) C dimC.le (invertibleSheafIsoZeroSchemeOfIsRegularSection G t reg)
  rw [← eqc, eqn, second]
  apply intersectionNumber_pos k s (C.subschemeι ≫ i) 1 dimC
  intro j; fin_cases j; exact ample

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance fixedRanksMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private noncomputable def sectionsLinear {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) {M H : X.Modules} (f : M ⟶ H) :
    globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k s H :=
  ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).map
    ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).map f)).hom

/-- Removing a fixed factor that is surjective on global sections cannot lower
the rank visible in the residual restriction to a closed subscheme. -/
theorem fixedRank_le_residualRank {k : Type u} [Field k] {X Z : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (i : Z ⟶ X) (M H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (f : M ⟶ H) (surj : Function.Surjective (f.app ⊤)) :
    Module.finrank k (LinearMap.range (recognitionRestriction s H i)) ≤
      Module.finrank k (LinearMap.range (recognitionRestriction s M i)) := by
  let a := recognitionRestriction s M i
  let b := recognitionRestriction s H i
  let g := sectionsLinear (i ≫ s) ((Scheme.Modules.pullback i).map f)
  have comm (x : globalSectionsOverField k s M) : b (sectionsLinear s f x) = g (a x) := by
    change pullbackSectionTop i H (f.app ⊤ x) =
      ((Scheme.Modules.pullback i).map f).app ⊤ (pullbackSectionTop i M x)
    exact (pullbackGlobalSections_eq_pullbackSectionTop i H (f.app ⊤ x)).symm.trans
      ((Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality i f x).trans
        (congrArg (fun y => ((Scheme.Modules.pullback i).map f).app ⊤ y)
          (pullbackGlobalSections_eq_pullbackSectionTop i M x)))
  let d : LinearMap.range a →ₗ[k] LinearMap.range b :=
    (g.comp (LinearMap.range a).subtype).codRestrict _ (by
      rintro ⟨z, x, rfl⟩
      exact ⟨sectionsLinear s f x, comm x⟩)
  have onto : Function.Surjective d := by
    rintro ⟨z, x, rfl⟩
    obtain ⟨y, hy⟩ := surj x
    refine ⟨⟨a y, y, rfl⟩, Subtype.ext ?_⟩
    exact (comm y).symm.trans (congrArg b hy)
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s M
  letI := recognitionSectionsFinite s M
  exact LinearMap.finrank_le_finrank_of_surjective onto

/-- Some member of the residual system has an integral surface component on
which at least two actual residual sections are independent. The four-surface
bound is applied on X with the original H. -/
theorem fixedResidual_movingComponent {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (f : M ⟶ H)
    (surj : Function.Surjective (f.app ⊤)) :
    ∃ (a : Γ(M, ⊤)) (P : X.IdealSheafData), a ≠ 0 ∧ IsIntegral P.subscheme ∧
      topologicalKrullDim P.subscheme = 2 ∧ (P.support : Set X) ⊆ (zeroScheme X M a).support ∧
      2 ≤ Module.finrank k (LinearMap.range (recognitionRestriction s M P.subschemeι)) := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s M
  letI := recognitionSectionsFinite s M
  let V := (⊤ : Submodule k (globalSectionsOverField k s M))
  have rank : Module.finrank k (globalSectionsOverField k s H) ≤
      Module.finrank k (globalSectionsOverField k s M) :=
    LinearMap.finrank_le_finrank_of_surjective (f := sectionsLinear s f) surj
  have dim : 2 ≤ Module.finrank k V := by
    rw [recognitionSectionCount s hd H ample sq cube] at rank
    simpa [V] using (show 2 ≤ Module.finrank k (globalSectionsOverField k s M) by omega)
  let e := Set.Infinite.natEmbedding (pencilSurfaces s M V) (pencilSurfaces_infinite s hd M V dim)
  let P (i : Fin 4) := (e i.val).1
  obtain ⟨i, hi⟩ := generationFourSurfaces s hd H ample sq cube P
    (fun a b eq => Fin.ext (e.injective (Subtype.ext eq)))
    (fun i => (e i.val).2.1) (fun i => (e i.val).2.2.1)
  obtain ⟨hint, dims, a, _, ha, inc⟩ := (e i.val).2
  exact ⟨a, P i, ha, hint, dims, inc, hi.trans (fixedRank_le_residualRank s (P i).subschemeι M H f surj)⟩

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On an integral subscheme on which the restricted linear system has rank at least
two, every member meets the subscheme, including members vanishing identically there. -/
theorem fixedMeeting_of_restrictionRank {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (P : X.IdealSheafData) [IsIntegral P.subscheme] (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M]
    (rank : 2 ≤ Module.finrank k (LinearMap.range (recognitionRestriction s M P.subschemeι)))
    (v : Γ(M, ⊤)) :
    ((P.support : Set X) ∩ (zeroScheme X M v).support).Nonempty := by
  let i := P.subschemeι
  let f := i ≫ s
  let G := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule P.subscheme G := isInvertible_pullbackObj i M
  letI : G.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f G
  letI := recognitionSectionsFinite f G
  have dim : 2 ≤ Module.finrank k (globalSectionsOverField k f G) :=
    rank.trans (Submodule.finrank_le (LinearMap.range (recognitionRestriction s M i)))
  let a := pullbackGlobalSections i M v
  have zeros : ((zeroScheme P.subscheme G a).support : Set P.subscheme).Nonempty := by
    by_cases ha : a = 0
    · rw [ha, AlgebraicGeometry.zeroScheme_zero, Scheme.IdealSheafData.support_bot]
      exact Set.univ_nonempty
    · exact fixedRestrictedZero_nonempty_of_rank f G dim a ha
  have pull : zeroScheme P.subscheme G a = (zeroScheme X M v).comap i :=
    Stacks.Divisors.zeroScheme_pullback i M v
  rw [pull, Scheme.IdealSheafData.support_comap] at zeros
  obtain ⟨p,hp⟩ := zeros
  refine ⟨i p, ?_, hp⟩
  rw [← P.range_subschemeι]
  exact Set.mem_range_self p

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u
namespace FanoThreefolds
attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance fixedAssemblyMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem member_effective {X : Scheme.{u}} [IsIntegral X] (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (a : Γ(M, ⊤)) (ha : a ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X M a) := by
  let t := Stacks.SheafOfModules.sectionsOfTop M a
  have ht : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M a
  have h := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M t).2
    (isRegularSection_of_eval_top_ne_zero M t (fun h => ha (ht.symm.trans h)))
  rwa [ht] at h

private theorem member_class {X : Scheme.{u}} [IsIntegral X] (M : X.Modules)
    [hM : Stacks.Ample.IsInvertibleModule X M] (a : Γ(M, ⊤)) (ha : a ≠ 0)
    [Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X M a)] :
    Stacks.Divisors.picardClass (zeroScheme X M a) = X.picardClass M hM := by
  let t := Stacks.SheafOfModules.sectionsOfTop M a
  have ht : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M a
  have e := invertibleSheafIsoZeroSchemeOfIsRegularSection M t
    (isRegularSection_of_eval_top_ne_zero M t (fun h => ha (ht.symm.trans h)))
  exact (X.picardClass_eq_iff _ _ _ _).2 ⟨(ht ▸ e).symm⟩

/-- If the fixed Cartier part B and the residual moving system realise the
scheme-theoretic product of members on X, the fixed Cartier part is empty. -/
theorem fixedDivisor_eq_top_of_residualSystem {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (B : X.IdealSheafData) [eff : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (M : X.Modules) [hM : Stacks.Ample.IsInvertibleModule X M] (f : M ⟶ H)
    (bij : Function.Bijective (f.app ⊤))
    (product : ∀ a : Γ(M, ⊤), a ≠ 0 → zeroScheme X H (f.app ⊤ a) = B * zeroScheme X M a)
    (free : ∀ P : X.IdealSheafData, IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
      ∃ a : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M a ≠ 0) : B = ⊤ := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  by_contra hB
  have ne : (B.support : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
    hB ((Scheme.IdealSheafData.support_eq_bot_iff B).mp (SetLike.coe_injective h))
  obtain ⟨a, P, ha, hp, _, inc, rank⟩ := fixedResidual_movingComponent s hd H ample sq cube M f bij.2
  letI : IsIntegral P.subscheme := hp
  let A := zeroScheme X M a
  letI eA : Stacks.Divisors.IsEffectiveCartierDivisor A := member_effective M a ha
  have hclass := member_class M a ha
  have nz (v : Γ(M, ⊤)) (hv : v ≠ 0) : f.app ⊤ v ≠ 0 :=
    fun eq => hv (bij.1 (eq.trans (map_zero (f.app ⊤).hom).symm))
  letI : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X H (f.app ⊤ a)) := member_effective H _ (nz a ha)
  have split : Stacks.Divisors.picardClass B + X.picardClass M hM = X.picardClass H hH :=
    calc
      _ = Stacks.Divisors.picardClass (B * A) := by rw [Stacks.Divisors.picardClass_mul, ← hclass]
      _ = _ := (Stacks.Divisors.picardClass_congr (product a ha).symm).trans (member_class H _ (nz a ha))
  obtain ⟨b, hb, rb⟩ := fixedCartier_regularSection s hd M ⟨a,ha⟩ free B eff
  have meetsP := fixedMeeting_of_restrictionRank s P M rank b
  let t := Stacks.SheafOfModules.sectionsOfTop H (f.app ⊤ b)
  have ht : t.eval (op ⊤) = f.app ⊤ b := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have reg := isRegularSection_of_eval_top_ne_zero H t (fun heq => nz b hb (ht.symm.trans heq))
  have meetsB := generationMemberFactorsMeet s hd H ample sq t reg B (zeroScheme X M b)
    (by rw [ht]; exact product b hb) ne (meetsP.mono fun _ hx => hx.2)
  have bm := fixedIntersection_positive_of_regular_restriction s hd H ample B M b rb meetsB
  obtain ⟨c, _, rc⟩ := fixedCartier_regularSection s hd M ⟨a,ha⟩ free A eA
  have meet := (fixedMeeting_of_restrictionRank s P M rank c).mono
    (show (P.support : Set X) ∩ (zeroScheme X M c).support ⊆
      (A.support : Set X) ∩ (zeroScheme X M c).support from fun _ hx => ⟨inc hx.1,hx.2⟩)
  have mm := fixedIntersection_positive_of_regular_restriction s hd H ample A M c rc meet
  change Stacks.Divisors.picardClass A = X.picardClass M hM at hclass
  rw [hclass] at mm
  exact fixedIntersection_obstruction s hd H sq cube _ _ split
    (fixedDivisor_ampleSquare_positive s hd H ample B ne) bm mm

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- The ideal generated by the ideals of zeros of every global section of `H`.
A closed subscheme is in the base scheme exactly when every section vanishes on it. -/
noncomputable def fixedCompleteBaseIdeal {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] : X.IdealSheafData :=
  ⨆ t : Γ(H, ⊤), zeroScheme X H t

theorem fixedCompleteBaseIdeal_le_iff {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (B : X.IdealSheafData) :
    fixedCompleteBaseIdeal H ≤ B ↔ ∀ t : Γ(H, ⊤), pullbackGlobalSections B.subschemeι H t = 0 := by
  change (⨆ t : Γ(H, ⊤), zeroScheme X H t) ≤ B ↔ _
  rw [iSup_le_iff]
  apply forall_congr'
  intro t
  rw [pullbackSection_eq_zero_iff_factorsThrough_zeroScheme,
    factorsThrough_ideal_iff_ideal_le_ker, B.ker_subschemeι]

/-- The scheme-theoretic fixed Cartier part agrees with the complete base ideal
at every point of codimension at most one in its support. -/
theorem fixedBaseCartier {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
    (reg : IsRegular X) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    ∃ B : X.IdealSheafData, Stacks.Divisors.IsEffectiveCartierDivisor B ∧
      fixedCompleteBaseIdeal H ≤ B ∧ ∃ U : X.Opens,
        B.comap U.ι = (fixedCompleteBaseIdeal H).comap U.ι ∧
        ∀ x ∈ (fixedCompleteBaseIdeal H).support, x ∉ U →
          (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) := by
  classical
  let Z := fixedCompleteBaseIdeal H
  let D := zeroScheme X H (t.eval (op ⊤))
  have eff := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr
    (isRegularSection_of_eval_top_ne_zero H t ht)
  have hle : D ≤ Z := le_iSup (fun a : Γ(H, ⊤) => zeroScheme X H a) _
  obtain ⟨S, prime, cover⟩ := exists_integral_effectiveCartierDivisors_cover_supportSet D eff (.inr reg)
  have coverZ : (Z.support : Set X) ⊆ ((⊥ : Closeds X) : Set X) ∪
      ⋃ q : S, (q.1.support : Set X) := by
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := cover x (Scheme.IdealSheafData.support_antitone hle hx)
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨J, hJ⟩, hxJ⟩)
  obtain ⟨a, effB, hB, U, eq, low⟩ := exists_effectiveCartierDivisor_agree_off_codimension_two
    X Z (fun q : S => q.1) ⊥ (fun q => prime q.1 q.2) (by simp) coverZ
  exact ⟨_, effB, hB, U, eq, low⟩

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance fixedResidualMultiplyMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] recognitionDivisorInvertible

/-- Multiplication of a residual section by the canonical section of its fixed divisor. -/
noncomputable def fixedResidualMultiply {X : Scheme.{u}} (M : X.Modules) (B : X.IdealSheafData) :
    M ⟶ M ⊗ Stacks.Divisors.divisorSheaf B :=
  (ρ_ M).inv ≫ M ◁ (Stacks.Divisors.divisorSheaf B).unitHomEquiv.symm
    (Stacks.Divisors.canonicalSection' B)

/-- On global sections, the multiplication morphism sends `a` to `a ⊗ 1_B`. -/
theorem fixedResidualMultiply_apply {X : Scheme.{u}} (M : X.Modules) (B : X.IdealSheafData)
    (a : Γ(M, ⊤)) :
    (fixedResidualMultiply M B).app ⊤ a = Stacks.SheafOfModules.tensorSectionsAt
      X.presheaf X.ringCatSheaf.2 (op ⊤) M (Stacks.Divisors.divisorSheaf B) a
        (Stacks.Divisors.divisorSheafGlobalSection B) := by
  let K := Stacks.Divisors.divisorSheaf B
  let b := Stacks.Divisors.canonicalSection' B
  let f : 𝟙_ X.Modules ⟶ K := K.unitHomEquiv.symm b
  have hunit : f.app ⊤ (1 : X.presheaf.obj (op ⊤)) = b.eval (op ⊤) :=
    congrArg (fun z : K.sections => z.eval (op ⊤)) (K.unitHomEquiv.apply_symm_apply b)
  change (M ◁ f).app ⊤ ((ρ_ M).inv.app ⊤ a) = _
  have hρ : (ρ_ M).inv.app ⊤ a = Stacks.SheafOfModules.tensorSectionsAt X.presheaf
      X.ringCatSheaf.2 (op ⊤) M (𝟙_ X.Modules) a (1 : X.presheaf.obj (op ⊤)) :=
    Stacks.SheafOfModules.tensorSections_rightUnitorInvAt X.presheaf X.ringCatSheaf.2 M _ _
  rw [hρ, ← MonoidalCategory.id_tensorHom M f]
  exact (Stacks.SheafOfModules.tensorSections_tensorMapAt X.presheaf X.ringCatSheaf.2
    (op ⊤) M M (𝟙_ X.Modules) K (𝟙 M) f a (1 : X.presheaf.obj (op ⊤))).trans
      (congrArg (fun z => Stacks.SheafOfModules.tensorSectionsAt X.presheaf X.ringCatSheaf.2
        (op ⊤) M K a z) hunit)

/-- Zero ideals retain the multiplicities of the fixed and residual effective divisors. -/
theorem fixedResidual_zeroScheme_mul {X : Scheme.{u}} [IsIntegral X]
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (B : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B]
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H) (a : Γ(M, ⊤)) (ha : a ≠ 0) :
    zeroScheme X H ((fixedResidualMultiply M B ≫ e.hom).app ⊤ a) = B * zeroScheme X M a := by
  let a' := Stacks.SheafOfModules.sectionsOfTop M a
  have ha' : a'.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero M a' (ha'.trans_ne ha)
  let C := zeroScheme X M (a'.eval (op ⊤))
  letI : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M a').mpr reg
  obtain ⟨j, hj⟩ := (existsUnique_invertibleSheafIso_zeroScheme X M a' reg).exists
  let K := Stacks.Divisors.divisorSheaf B
  let q : Stacks.Divisors.sumSheaf C B ≅ M ⊗ K :=
    Stacks.SheafOfModules.Invertible.tensorProductIso X.presheaf X.ringCatSheaf.2 j (Iso.refl K)
  have hp : q.hom.app ⊤ (Stacks.Divisors.canonicalSectionTensor C B) =
      (fixedResidualMultiply M B).app ⊤ a := by
    rw [fixedResidualMultiply_apply]
    exact (Stacks.SheafOfModules.tensorSections_tensorProductIsoAt X.presheaf X.ringCatSheaf.2
      (op ⊤) (Stacks.Divisors.divisorSheaf C) M K K j (Iso.refl K)
      (Stacks.Divisors.divisorSheafGlobalSection C) (Stacks.Divisors.divisorSheafGlobalSection B)).trans
      (congrArg (fun z => Stacks.SheafOfModules.tensorSectionsAt X.presheaf X.ringCatSheaf.2
        (op ⊤) M K z (Stacks.Divisors.divisorSheafGlobalSection B)) (hj.trans ha'))
  have h := zeroScheme_eq_of_iso (q ≪≫ e) (congrArg (fun z => e.hom.app ⊤ z) hp)
  change zeroScheme X (Stacks.Divisors.sumSheaf C B) (Stacks.Divisors.canonicalSectionTensor C B) =
    zeroScheme X H ((fixedResidualMultiply M B ≫ e.hom).app ⊤ a) at h
  exact h.symm.trans ((Stacks.Divisors.zeroScheme_canonicalSectionTensor C B).trans
    ((mul_comm C B).trans (congrArg (fun z => B * zeroScheme X M z) ha')))

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance fixedResidualSectionsMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] recognitionDivisorInvertible

/-- A fixed Cartier divisor contributes the same factor to the line of every member. -/
theorem exists_fixedResidual_line {X : Scheme.{u}} [IsIntegral X]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0)
    (B : X.IdealSheafData) (eff : Stacks.Divisors.IsEffectiveCartierDivisor B)
    (hB : fixedCompleteBaseIdeal H ≤ B) :
    ∃ (M : X.Modules), Stacks.Ample.IsInvertibleModule X M ∧
      Nonempty (M ⊗ Stacks.Divisors.divisorSheaf B ≅ H) := by
  letI := eff
  let D := zeroScheme X H (t.eval (op ⊤))
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  have effD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg
  have le : D ≤ fixedCompleteBaseIdeal H := le_iSup (fun a : Γ(H, ⊤) => zeroScheme X H a) _
  obtain ⟨J, effJ, hJ⟩ := exists_isEffectiveCartierDivisor_mul_eq_of_le B D eff effD (le.trans hB)
  letI := effJ
  have prod : J * B = D := (mul_comm _ _).trans hJ.symm
  obtain ⟨i, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme X H t reg).exists
  exact ⟨Stacks.Divisors.divisorSheaf J, Stacks.Divisors.isInvertible_divisorSheaf J,
    ⟨Stacks.Divisors.invertibleSheafSumIso J B ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf prod) ≪≫ i⟩⟩

/-- Removing a fixed divisor gives a linear-system isomorphism on genuine global sections. -/
theorem fixedResidual_sections_bijective {X : Scheme.{u}}
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (B : X.IdealSheafData) [effB : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (hB : fixedCompleteBaseIdeal H ≤ B) (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H) :
    Function.Bijective ((fixedResidualMultiply M B ≫ e.hom).app ⊤) := by
  let K := Stacks.Divisors.divisorSheaf B
  let b := Stacks.Divisors.canonicalSection' B
  let Q := zeroScheme X K (b.eval (op ⊤))
  have hQ : Q = B := Stacks.Divisors.zeroScheme_canonicalSection B
  have reg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X K b).mp
    (show Stacks.Divisors.IsEffectiveCartierDivisor Q from hQ.symm ▸ effB)
  let F := fixedResidualMultiply M B
  let G := (Scheme.Modules.pullbackPushforwardAdjunction Q.subschemeι).unit.app (M ⊗ K)
  obtain ⟨w, hw⟩ := shortExact_zeroScheme_twist_of_isRegularSection X K b reg M
  have exactS : (ShortComplex.mk F G w).ShortExact := hw
  letI : Mono F := exactS.mono_f
  have he : Function.Bijective (e.hom.app ⊤) :=
    ⟨Function.LeftInverse.injective (Scheme.Modules.app_inv_app e ⊤),
      Function.RightInverse.surjective (Scheme.Modules.app_inv_app e.symm ⊤)⟩
  apply he.comp
  refine ⟨Stacks.AlgebraicGeometry.Modules.injective_app_of_mono F ⊤, fun z =>
    Stacks.AlgebraicGeometry.Modules.exists_app_eq_of_exact F G w exactS.exact ⊤ z ?_⟩
  have hz : zeroScheme X H (e.hom.app ⊤ z) ≤ Q :=
    (le_iSup (fun a : Γ(H, ⊤) => zeroScheme X H a) _).trans (hB.trans_eq hQ.symm)
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatSheaf.2 H).mpr
      (recognitionDivisorInvertible X H)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.2
      (M ⊗ Stacks.Divisors.divisorSheaf B : X.Modules) :=
    (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 e.symm).toAlgebraicGeometry
  have hz' := (zeroScheme_eq_of_iso e (rfl : e.hom.app ⊤ z = _)).le.trans hz
  change ((Scheme.Modules.pullbackPushforwardAdjunction Q.subschemeι).unit.app (M ⊗ K)).app ⊤ z = 0
  change (ConcreteCategory.hom (((Scheme.Modules.pullbackPushforwardAdjunction
    Q.subschemeι).unit.app (M ⊗ K)).app ⊤)) z = 0
  rw [← pullbackGlobalSections_eq_unit]
  apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X (M ⊗ K) z Q.subschemeι).mpr
  rw [factorsThrough_ideal_iff_ideal_le_ker, Q.ker_subschemeι]
  exact hz'

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance fixedResidualSystemMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] recognitionDivisorInvertible

/-- A Cartier ideal cannot be contained in its product with a proper ideal locally
at a point of the latter. Cancel a regular generator on an affine neighbourhood. -/
theorem fixedCartier_notMem_support_of_le_mul {X : Scheme.{u}}
    (B J : X.IdealSheafData) (eff : Stacks.Divisors.IsEffectiveCartierDivisor B)
    (h : B ≤ B * J) (x : X) : x ∉ J.support := by
  obtain ⟨V, hV, hx, f, hf, gen⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor B eff x
  let A : X.affineOpens := ⟨V, hV⟩
  have hA : B.ideal A ≤ B.ideal A * J.ideal A := h A
  rw [show B.ideal A = Ideal.span {f} from gen] at hA
  obtain ⟨z, hz, heq⟩ := Ideal.mem_span_singleton_mul.mp (hA (Ideal.mem_span_singleton_self f))
  have hz1 : z = 1 := hf.left (heq.trans (mul_one f).symm)
  have top : J.ideal A = ⊤ := (J.ideal A).eq_top_iff_one.mpr (hz1 ▸ hz)
  intro hxJ
  have atV := (J.mem_supportSet_iff_of_mem (U := A) hx).mp
    (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mpr hxJ)
  exact (by simpa [top] using atV : x ∉ (A : X.Opens)) hx

/-- After extracting the Cartier part, the complete residual base locus has no
point of codimension zero or one. In particular, at every such point a residual
section has nonzero value in its actual fibre. -/
theorem fixedResidual_avoids_codimension_one {X : Scheme.{u}} [IsIntegral X]
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (B : X.IdealSheafData) [eff : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H)
    (surj : Function.Surjective ((fixedResidualMultiply M B ≫ e.hom).app ⊤))
    (U : X.Opens) (onU : B.comap U.ι = (fixedCompleteBaseIdeal H).comap U.ι)
    (large : ∀ x ∈ (fixedCompleteBaseIdeal H).support, x ∉ U →
      (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x))
    (x : X) (hx : codimension (IrreducibleCloseds.closureSingleton x) < (2 : ℕ∞)) :
    ∃ a : Γ(M, ⊤), x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M a := by
  classical
  let J := fixedCompleteBaseIdeal M
  let I := fixedCompleteBaseIdeal H
  have hIJ : I ≤ B * J := by
    apply iSup_le
    intro t
    obtain ⟨v, rfl⟩ := surj t
    by_cases h : v = 0
    · rw [h, map_zero, AlgebraicGeometry.zeroScheme_zero]; exact bot_le
    · rw [fixedResidual_zeroScheme_mul M H B e v h]
      exact fun V => Ideal.mul_mono_right ((le_iSup (fun a : Γ(M, ⊤) => zeroScheme X M a) v :
        zeroScheme X M v ≤ J) V)
  have outside : x ∉ J.support := by
    intro hxJ
    have hxI : x ∈ I.support := Scheme.IdealSheafData.support_antitone hIJ
      (show x ∈ (B * J).support from (B.support_mul J).symm ▸ Or.inr hxJ)
    have hxU : x ∈ U := by by_contra h; exact (not_le_of_gt hx) (large x hxI h)
    have sub := Scheme.IdealSheafData.comap_mono U.ι hIJ
    change (fixedCompleteBaseIdeal H).comap U.ι ≤ (B * J).comap U.ι at sub
    rw [← onU, comap_mul] at sub
    have avoid := fixedCartier_notMem_support_of_le_mul _ _
      (Stacks.Divisors.isPullbackDefined_of_flat U.ι B eff) sub (⟨x, hxU⟩ : U.toScheme)
    rw [Scheme.IdealSheafData.support_comap] at avoid
    exact avoid hxJ
  have all : ¬ ∀ v : Γ(M, ⊤), x ∈ (zeroScheme X M v).support := by
    simpa only [J, fixedCompleteBaseIdeal, Scheme.IdealSheafData.support_iSup, Closeds.mem_iInf] using outside
  obtain ⟨v,hv⟩ := not_forall.mp all
  exact ⟨v, (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M v x).mpr
    (fun h => hv (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp h))⟩

/-- The fixed-divisor decomposition on the original regular integral scheme. It
recovers every section, retains divisor multiplicities, and its complete residual
system is generated at every point of codimension at most one. -/
theorem exists_fixedResidualSystem {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X]
    (reg : IsRegular X) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    ∃ (B : X.IdealSheafData) (_ : Stacks.Divisors.IsEffectiveCartierDivisor B)
      (M : X.Modules) (invM : Stacks.Ample.IsInvertibleModule X M),
      letI := invM
      ∃ (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H),
      Function.Bijective ((fixedResidualMultiply M B ≫ e.hom).app ⊤) ∧
      (∀ (a : Γ(M, ⊤)), a ≠ 0 → zeroScheme X H ((fixedResidualMultiply M B ≫ e.hom).app ⊤ a) =
        B * zeroScheme X M a) ∧
      ∀ (x : X), codimension (IrreducibleCloseds.closureSingleton x) < (2 : ℕ∞) →
        ∃ a : Γ(M, ⊤), x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M a := by
  obtain ⟨B,effB,hB,U,onU,large⟩ := fixedBaseCartier reg H t ht
  letI := effB
  obtain ⟨M,invM,⟨e⟩⟩ := exists_fixedResidual_line H t ht B effB hB
  letI := invM
  have bij := fixedResidual_sections_bijective M H B hB e
  exact ⟨B, effB, M, invM, e, bij, fixedResidual_zeroScheme_mul M H B e,
    fixedResidual_avoids_codimension_one M H B e bij.surjective U onU large⟩

/-- Generic points of every component of an effective Cartier divisor have
codimension one, at the spelling used by residual-system avoidance. -/
theorem fixedCartier_component_generic_codimension {X : Scheme.{u}} [IsLocallyNoetherian X]
    (D : X.IdealSheafData) (eff : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (p : D.subscheme) (hp : p ∈ genericPoints D.subscheme) :
    codimension (IrreducibleCloseds.closureSingleton (D.subschemeι p)) = 1 := by
  apply (ringKrullDim_stalk_eq_one_iff_codimension_closureSingleton_eq_one _).mp
  apply ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor D eff p
  exact ⟨genericPoints.component ⟨p, hp⟩, genericPoints.isGenericPoint ⟨p, hp⟩⟩

/-- Generation in codimension one gives a nonzero restriction on each integral
closed surface of a threefold over the original field. -/
theorem fixedResidual_detects_surfaces {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (hd : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (avoid : ∀ (x : X), codimension (IrreducibleCloseds.closureSingleton x) < (2 : ℕ∞) →
      ∃ a : Γ(M, ⊤), x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M a)
    (P : X.IdealSheafData) (hint : IsIntegral P.subscheme) (dim : topologicalKrullDim P.subscheme = 2) :
    ∃ a : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M a ≠ 0 := by
  letI := hint
  let i := P.subschemeι
  let z := genericPoint P.subscheme
  let x := i z
  have gen : IsGenericPoint x (Set.range i.base) := by
    simpa only [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] using
      (genericPoint_spec P.subscheme).image i.continuous
  have f := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X s x
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s x, hd,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k X s x, gen.def,
    topologicalKrullDim_range_eq i, dim] at f
  have localDim : ringKrullDim (X.presheaf.stalk x) = 1 :=
    (ENat.WithBot.natCast_add_cancel (c := 2)).mp (show (2 : WithBot ℕ∞) + _ = 2 + 1 from f.symm)
  have codim := (ringKrullDim_stalk_eq_one_iff_codimension_closureSingleton_eq_one x).mp localDim
  obtain ⟨a,ha⟩ := avoid x (by rw [codim]; decide)
  refine ⟨a, fun h => ?_⟩
  let G := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule P.subscheme G := isInvertible_pullbackObj i M
  have hp : z ∈ Stacks.NonvanishingOpen.nonvanishingOpen P.subscheme G (pullbackGlobalSections i M a) := by
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact ha
  have hn := (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff P.subscheme G _ z).mp hp
  have heq : pullbackGlobalSections i M a = 0 := h
  exact hn ((congrArg (fun w : Γ(G, ⊤) =>
    (G.presheaf.Γgerm z).hom w ∈ Stacks.ModuleStalk.maximalSmul G z) heq).mpr
      (by rw [map_zero]; exact Submodule.zero_mem _))

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
universe u
namespace FanoThreefolds
attribute [local instance] recognitionDivisorInvertible

/-- A fibre witness at the generic point gives nonzero restriction to the
actual closed subscheme. -/
theorem fixedRestriction_ne_zero_of_generic {X : Scheme.{u}} (P : X.IdealSheafData)
    [IsIntegral P.subscheme] (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (a : Γ(M, ⊤))
    (h : P.subschemeι (genericPoint P.subscheme) ∈ Stacks.NonvanishingOpen.nonvanishingOpen X M a) :
    pullbackGlobalSections P.subschemeι M a ≠ 0 := by
  let N := (Scheme.Modules.pullback P.subschemeι).obj M
  letI : Stacks.Ample.IsInvertibleModule P.subscheme N := isInvertible_pullbackObj _ _
  have hp : genericPoint P.subscheme ∈ Stacks.NonvanishingOpen.nonvanishingOpen P.subscheme N
      (pullbackGlobalSections P.subschemeι M a) := by
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact h
  rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hp
  intro eq
  exact hp (by rw [eq, map_zero]; exact Submodule.zero_mem _)

/-- The complete system of H has no fixed prime divisor on the original X. -/
theorem intrinsicCubicNoFixedDivisor_proved : IntrinsicCubicNoFixedDivisorStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample sq cube
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  let reg : IsRegular X := (isRegular_iff_regular_stalks X).2
    ⟨inferInstance, isRegularLocalRing_stalk_of_smooth_over_field s⟩
  have rank := recognitionSectionCount s hd H ample sq cube
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨t, ht⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let a := Stacks.SheafOfModules.sectionsOfTop H (t : Γ(H, ⊤))
  obtain ⟨B, eff, M, inv, e, bij, product, moves⟩ := exists_fixedResidualSystem reg H a
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne ht)
  letI := eff
  letI := inv
  let f := fixedResidualMultiply M B ≫ e.hom
  have free (P : X.IdealSheafData) (hint : IsIntegral P.subscheme) (dim : topologicalKrullDim P.subscheme = 2) :
      ∃ a : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M a ≠ 0 := by
    exact fixedResidual_detects_surfaces s hd M moves P hint dim
  have empty := fixedDivisor_eq_top_of_residualSystem s hd H ample sq cube B M f bij product free
  intro P hint dim
  letI := hint
  let y := P.subschemeι (genericPoint P.subscheme)
  obtain ⟨b, nonzero⟩ := free P hint dim
  have hb := fixedPrime_nonvanishing P M b nonzero
  have hn : b ≠ 0 := by
    intro heq
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff, heq, map_zero] at hb
    exact hb (Submodule.zero_mem _)
  refine ⟨f.app ⊤ b, fixedRestriction_ne_zero_of_generic P H _ ?_⟩
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (f.app ⊤ b) y).2
  change y ∉ (zeroScheme X H (f.app ⊤ b)).support
  rw [product b hn, empty, Scheme.IdealSheafData.top_mul]
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M b y).1 hb

end FanoThreefolds

end
