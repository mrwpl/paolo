import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Decomposition
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.AutomaticProperties
import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
import Mathlib.Data.Fintype.Lattice
import FanoThreefolds.GenerationProposal
import FanoThreefolds.CubicIndex
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.Divisors.QuasiAffineDivisorRepresentation
import Mathlib.Algebra.Module.Submodule.Union
import FanoThreefolds.RecognitionPairKernel
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SerreCondition
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Serre
import StacksFrontier.AlgebraicGeometry.Properties.SerreStructureSheaf
import StacksFrontier.AlgebraicGeometry.Meromorphic.NoEmbeddedPoints
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.AlgebraicGeometry.Properties.Regular

/-! ## Component degrees and multiplicities -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance componentMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)

include hd ample square cube in
/-- Every member of the actual fundamental system has dimension two and hyperplane square
three on its full scheme structure, including when its divisor has multiplicities. -/
theorem generationMemberDegree (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    ∃ d : topologicalKrullDim D.subscheme = 2,
      selfIntersectionNumber k s D.subschemeι 2 d.le H = 3 := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let O := SheafOfModules.unit D.subscheme.ringCatSheaf
  have first := recognitionFundamentalMemberRestriction s hd H ample square cube t ht
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := first.2.1
  have constants := (recognitionMemberStructureLow s hd H ample square t first.1).1
  letI : Nonempty D.subscheme := by
    by_contra h
    letI : IsEmpty D.subscheme := not_nonempty_iff.mp h
    letI : Subsingleton (globalSectionsOverField k (D.subschemeι ≫ s) O) :=
      inferInstanceAs (Subsingleton Γ(D.subscheme, ⊤))
    have zero : Module.finrank k (globalSectionsOverField k (D.subschemeι ≫ s) O) = 0 :=
      Module.finrank_zero_of_subsingleton
    have one : Module.finrank k (globalSectionsOverField k (D.subschemeι ≫ s) O) = 1 :=
      (finrank_globalSectionsOverField k (D.subschemeι ≫ s) O).trans constants
    omega
  have dimD : topologicalKrullDim D.subscheme = 2 :=
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D inferInstance (d := 2) hd
  refine ⟨dimD, ?_⟩
  have eqn := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 hd.le
    (fun _ => H) D dimD.le (((Scheme.Modules.pullbackId X).app H) ≪≫
      invertibleSheafIsoZeroSchemeOfIsRegularSection H t first.1)
  change intersectionNumber k s (𝟙 X) 3 hd.le (fun _ => H) = 3 at cube
  change intersectionNumber k s D.subschemeι 2 dimD.le (fun _ => H) = 3
  simpa only [Category.comp_id] using eqn.symm.trans cube

/-- A scheme-theoretic member of the fundamental system cannot be a nontrivial multiple
of an effective Cartier divisor. This also applies to a hypothetical multiple fixed prime. -/
theorem generationMember_ne_power {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X] (d : topologicalKrullDim X ≤ 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    (three : selfIntersectionNumber k s (𝟙 X) 3 d H = 3)
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t)
    (B : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B]
    (n : ℕ) (hn : 2 ≤ n) : zeroScheme X H (t.eval (op ⊤)) ≠ B ^ n := by
  intro eqn
  let L := Stacks.Divisors.divisorSheaf B
  letI hL : Stacks.Ample.IsInvertibleModule X L := Stacks.Divisors.isInvertible_divisorSheaf B
  let iso : H ≅ Stacks.Divisors.invertibleSheaf' (B ^ n) :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection H t reg ≪≫
      eqToIso (congrArg Stacks.Divisors.invertibleSheaf' eqn)
  have multiple : X.picardClass H hH = (n : ℤ) • X.picardClass L hL :=
    ((X.picardClass_eq_iff H _ hH (Stacks.Divisors.isInvertible_invertibleSheaf_picard (B ^ n))).mpr
      ⟨iso⟩).trans (Stacks.Divisors.picardClass_pow B n)
  have scales := cube_of_picardClass_eq_zsmul s d H L (n : ℤ) multiple
  have divides : (n : ℤ) ^ 3 ∣ 3 := ⟨_, three.symm.trans scales⟩
  have upper := Int.le_of_dvd (by decide : 0 < (3 : ℤ)) divides
  have lower := pow_le_pow_left₀ (by decide : 0 ≤ (2 : ℤ)) (show (2 : ℤ) ≤ n by exact_mod_cast hn) 3
  omega

/-- The sheaf whose generic lengths record the multiplicities of a closed subscheme. -/
noncomputable abbrev memberStructureModule {X : Scheme.{u}} (D : X.IdealSheafData) : X.Modules :=
  (Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme)

include hd ample square cube in
/-- The positive integer lengths of the surface components of each member, weighted by
their positive individual hyperplane squares, sum to precisely three. -/
theorem generationMemberComponentDegrees (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let F := memberStructureModule D
    ∃ d : topologicalKrullDim D.subscheme = 2,
      let degree := fun W : TopDimIntegralSubscheme F =>
        selfIntersectionNumber k s W.1.subschemeι 2
          (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme D.subschemeι d W) H
      (∀ W, 0 < Stacks.Chow.sheafMultiplicity F W.genericPt ∧ 0 < degree W) ∧
      (∑ᶠ W, Stacks.Chow.sheafMultiplicity F W.genericPt * degree W) = 3 := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let F := memberStructureModule D
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨d, total⟩ := generationMemberDegree s hd H ample square cube t ht
  letI : (Stacks.Ample.unitModule D.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (D.subschemeι ≫ s)
  letI : F.IsCoherent := isCoherent_pushforward_of_isClosedImmersion D.subschemeι _
  have supportDim : topologicalKrullDim (_root_.SheafOfModules.supp F) = 2 := by
    change topologicalKrullDim (_root_.SheafOfModules.supp
      ((Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme))) = 2
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq D.subschemeι, d]
  refine ⟨d, fun W => ⟨sheafMultiplicity_genericPt_pos k s F W, ?_⟩, ?_⟩
  · exact selfIntersectionNumber_pos k s W.1.subschemeι 2 (W.2.2.2.trans supportDim) H ample
  · exact (intersectionNumber_eq_sum_topDimComponents k s D.subschemeι 2 d (fun _ => H)).symm.trans total

end FanoThreefolds

end

/-! ## Finite avoidance for sections -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- Sections with zero value in the residue-field fibre at the given scheme point. -/
private noncomputable def fibreZeroSpace {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (G : X.Modules) (x : X) :
    Submodule k (globalSectionsOverField k s G) where
  carrier := {v | (G.presheaf.Γgerm x).hom v ∈ Stacks.ModuleStalk.maximalSmul G x}
  zero_mem' := Eq.mpr
    (congrArg (· ∈ Stacks.ModuleStalk.maximalSmul G x) (map_zero (G.presheaf.Γgerm x).hom))
    (Submodule.zero_mem _)
  add_mem' {a b} ha hb :=
    (fun (v w : Γ(G, ⊤)) (hv : (G.presheaf.Γgerm x).hom v ∈ Stacks.ModuleStalk.maximalSmul G x)
        (hw : (G.presheaf.Γgerm x).hom w ∈ Stacks.ModuleStalk.maximalSmul G x) =>
      Eq.mpr (congrArg (· ∈ Stacks.ModuleStalk.maximalSmul G x)
        (map_add (G.presheaf.Γgerm x).hom v w)) (Submodule.add_mem _ hv hw)) a b ha hb
  smul_mem' c a ha :=
    (fun (r : Γ(X, ⊤)) (v : Γ(G, ⊤)) (hv : (G.presheaf.Γgerm x).hom v ∈ Stacks.ModuleStalk.maximalSmul G x) =>
      Eq.mpr (congrArg (· ∈ Stacks.ModuleStalk.maximalSmul G x)
        (Stacks.ModuleStalk.Γgerm_smul G x r v)) (Submodule.smul_mem _ _ hv))
      (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom c) a ha

/-- On any finite set of scheme points a single section can be chosen to vanish only at
the base points of the full space of sections. This includes nonclosed points. -/
theorem exists_section_detecting_fixed_points {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (G : X.Modules) (T : Set X) (fin : T.Finite) :
    ∃ a : Γ(G, ⊤), ∀ x ∈ T, (G.presheaf.Γgerm x).hom a ∈ Stacks.ModuleStalk.maximalSmul G x ↔
      ∀ b : Γ(G, ⊤), (G.presheaf.Γgerm x).hom b ∈ Stacks.ModuleStalk.maximalSmul G x := by
  classical
  let U := {x : X | x ∈ T ∧ fibreZeroSpace s G x ≠ ⊤}
  letI : Finite U := (fin.subset (show U ⊆ T from fun _ h => h.1)).to_subtype
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun x : U => fibreZeroSpace s G x.1) (fun x => x.2.2)
  refine ⟨a, fun x hx => ⟨fun h b => ?_, fun h => h a⟩⟩
  have top : fibreZeroSpace s G x = ⊤ := by
    by_contra hn
    exact ha ⟨x, hx, hn⟩ h
  have all (v : globalSectionsOverField k s G) : v ∈ fibreZeroSpace s G x := by rw [top]; exact Submodule.mem_top
  exact all b

@[instance_reducible] noncomputable local instance avoidanceMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- On any nonzero fundamental member, the exact obstruction to choosing a regular second
cut from the original linear system is a base point among its associated points. -/
theorem generationRegularSecondCut_iff {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    (∃ b : Γ(H, ⊤), IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property
      (Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i H b))) ↔
    ∀ x ∈ Stacks.Divisors.schemeAssociatedPoints D.subscheme,
      ∃ b : Γ(H, ⊤), i x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X H b := by
  intro D i G
  let p := i ≫ s
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace D.subschemeι
  letI : IsNoetherian D.subscheme := ⟨⟩
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let Ass := Stacks.Divisors.schemeAssociatedPoints D.subscheme
  have eqv (b : Γ(H, ⊤)) (x : D.subscheme) :
      (G.presheaf.Γgerm x).hom (pullbackGlobalSections i H b) ∉ Stacks.ModuleStalk.maximalSmul G x ↔
        i x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X H b := by
    rw [← Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff D.subscheme G _ x,
      Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    rfl
  constructor
  · rintro ⟨b, hb⟩ x hx
    have hn := (Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul G _).mp hb x hx
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top G (pullbackGlobalSections i H b)] at hn
    exact ⟨b, (eqv b x).mp hn⟩
  · intro outside
    obtain ⟨v, hv⟩ := exists_section_detecting_fixed_points p G Ass
      (Stacks.Divisors.finite_schemeAssociatedPoints D.subscheme)
    have lifts := (recognitionFundamentalMemberRestriction s hd H ample square cube t ht).2.2.1
    obtain ⟨b, rfl⟩ := lifts v
    refine ⟨b, (Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul G _).mpr
      (fun x hx => ?_)⟩
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top G (pullbackGlobalSections i H b)]
    obtain ⟨c, hc⟩ := outside x hx
    exact fun h => (eqv c x).mpr hc ((hv x hx).mp h (pullbackGlobalSections i H c))

end FanoThreefolds

end

/-! ## Restrictions to four integral surfaces -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance fourSurfacesMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)

include hd ample square cube in
/-- At most three distinct integral surfaces occur in any member of the fundamental system. -/
theorem generationMemberComponentCount (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    Nat.card (TopDimIntegralSubscheme (memberStructureModule D)) ≤ 3 := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  let D := zeroScheme X H (t.eval (op ⊤))
  let F := memberStructureModule D
  letI : (Stacks.Ample.unitModule D.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (D.subschemeι ≫ s)
  letI : F.IsCoherent := isCoherent_pushforward_of_isClosedImmersion D.subschemeι _
  letI : Finite (TopDimIntegralSubscheme F) := finite_topDimIntegralSubscheme k s F
  letI := Fintype.ofFinite (TopDimIntegralSubscheme F)
  obtain ⟨d, positive, total⟩ := generationMemberComponentDegrees s hd H ample square cube t ht
  change Nat.card (TopDimIntegralSubscheme F) ≤ 3
  rw [Nat.card_eq_fintype_card]
  rw [finsum_eq_sum_of_fintype] at total
  have le : (Fintype.card (TopDimIntegralSubscheme F) : ℤ) ≤ 3 := by
    calc
      _ = ∑ _W : TopDimIntegralSubscheme F, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun W _ => by have h := Int.mul_pos (positive W).1 (positive W).2; omega)
      _ = 3 := total
  exact_mod_cast le

include hd ample square cube in
/-- Among any four distinct integral surfaces on the threefold, some surface sees at least
two independent restrictions of the original five-dimensional space of sections. -/
theorem generationFourSurfaces (P : Fin 4 → X.IdealSheafData) (distinct : Function.Injective P)
    (integral : ∀ i, IsIntegral (P i).subscheme)
    (dimensions : ∀ i, topologicalKrullDim (P i).subscheme = 2) :
    ∃ i, 2 ≤ Module.finrank k (LinearMap.range (recognitionRestriction s H (P i).subschemeι)) := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  by_contra! small
  let V := globalSectionsOverField k s H
  let f (i : Fin 4) := recognitionRestriction s H (P i).subschemeι
  have hV : Module.finrank k V = 5 := recognitionSectionCount s hd H ample square cube
  letI : Module.Finite k V := Module.finite_of_finrank_pos (R := k) (by omega)
  let g : V →ₗ[k] (∀ i, LinearMap.range (f i)) := LinearMap.pi (fun i => (f i).rangeRestrict)
  have bound : Module.finrank k (∀ i, LinearMap.range (f i)) ≤ 4 := by
    rw [Module.finrank_pi_fintype]
    calc
      _ ≤ ∑ _i : Fin 4, 1 := Finset.sum_le_sum fun i _ => by exact Nat.le_of_lt_succ (small i)
      _ = 4 := by simp
  have notinj : ¬ Function.Injective g := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    omega
  have kerNe : LinearMap.ker g ≠ ⊥ := fun h => notinj (LinearMap.ker_eq_bot.mp h)
  obtain ⟨v, hv, nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kerNe
  let t := Stacks.PresheafOfModules.sectionOfTop H.val (v : Γ(H, ⊤))
  have evalt : t.eval (op ⊤) = v := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have ht : t.eval (op ⊤) ≠ 0 := by rwa [evalt]
  let D := zeroScheme X H (t.eval (op ⊤))
  let F := memberStructureModule D
  obtain ⟨dimD, _⟩ := generationMemberDegree s hd H ample square cube t ht
  have dimF : topologicalKrullDim (_root_.SheafOfModules.supp F) = 2 := by
    change topologicalKrullDim (_root_.SheafOfModules.supp
      ((Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme))) = 2
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq D.subschemeι, dimD]
  have contained (i : Fin 4) : D ≤ P i := by
    have eqv : f i v = 0 := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hv) i)
    have vanish : pullbackGlobalSections (P i).subschemeι H (t.eval (op ⊤)) = 0 := by
      rw [evalt]
      exact (pullbackGlobalSections_eq_pullbackSectionTop (P i).subschemeι H v).trans eqv
    have factor := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H _ (P i).subschemeι).mp vanish
    simpa using (factorsThrough_ideal_iff_ideal_le_ker D (P i).subschemeι).mp factor
  let into (i : Fin 4) : TopDimIntegralSubscheme F :=
    ⟨P i, integral i, by
      change (P i).support.carrier ⊆ _root_.SheafOfModules.supp
        ((Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme))
      rw [Stacks.Chow.supp_pushforwardStructureSheaf, D.range_subschemeι]
      exact Scheme.IdealSheafData.support_antitone (contained i), (dimensions i).trans dimF.symm⟩
  have inj : Function.Injective into := fun _ _ eq => distinct (congrArg Subtype.val eq)
  letI : (Stacks.Ample.unitModule D.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (D.subschemeι ≫ s)
  letI : F.IsCoherent := isCoherent_pushforward_of_isClosedImmersion D.subschemeι _
  letI : Finite (TopDimIntegralSubscheme F) := finite_topDimIntegralSubscheme k s F
  have lower := Nat.card_le_card_of_injective into inj
  have upper := generationMemberComponentCount s hd H ample square cube t ht
  change Nat.card (TopDimIntegralSubscheme F) ≤ 3 at upper
  simp only [Nat.card_fin] at lower
  omega

end FanoThreefolds

end

/-! ## Associated points of a first member -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- A Cartier member on the original smooth scheme has no associated points besides
the generic points of its irreducible components; the member may be nonreduced. -/
theorem generationMemberAssociated {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (D : X.IdealSheafData)
    (cartier : Stacks.Divisors.IsEffectiveCartierDivisor D) :
    Stacks.Divisors.schemeAssociatedPoints D.subscheme = genericPoints D.subscheme := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  have reg : IsRegular X := (isRegular_iff_regular_stalks X).2
    ⟨inferInstance, isRegularLocalRing_stalk_of_smooth_over_field s⟩
  letI : IsNormal X := isNormal_of_isRegular X reg
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have one := isNormal_effectiveCartierDivisor_hasPropertySk_one X D cartier
  apply schemeAssociatedPoints_eq_genericPoints_of_hasNoEmbeddedPoints
  let O := SheafOfModules.unit D.subscheme.ringCatSheaf
  letI : O.IsCoherent := by dsimp [O]; infer_instance
  exact (hasNoEmbeddedAssociatedPoints_iff_hasPropertySk_one D.subscheme O).2
    ((structureSheaf_sheafHasPropertySk_one_iff D.subscheme).2 one)

@[instance_reducible] noncomputable local instance genericCutMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A section on X gives a regular second cut on a fundamental member if and only if
none of its irreducible components is fixed by the complete linear system. -/
theorem generationRegularSecondCut_iff_noFixedComponent {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    (∃ b : Γ(H, ⊤), IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property
      (Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i H b))) ↔
    ∀ x ∈ genericPoints D.subscheme, ∃ b : Γ(H, ⊤), i x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X H b := by
  let D := zeroScheme X H (t.eval (op ⊤))
  have eff := (recognitionFundamentalMemberRestriction s hd H ample square cube t ht).2.1
  intro D i G
  rw [← generationMemberAssociated s D eff]
  exact generationRegularSecondCut_iff s hd H ample square cube t ht

end FanoThreefolds

end

/-! ## Moving surface components of a pencil -/

section


open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- Every point on a Cartier divisor on an integral threefold of finite type over a field
lies on a reduced integral surface contained in its support. -/
theorem exists_member_surface_through {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsIntegral X] (hd : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) (cartier : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (x : X) (hx : x ∈ D.support) :
    ∃ P : X.IdealSheafData, IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2 ∧
      x ∈ P.support ∧ (P.support : Set X) ⊆ D.support := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨z, rfl⟩ : x ∈ Set.range D.subschemeι := D.range_subschemeι ▸ hx
  let C : irreducibleComponents D.subscheme :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  let η := (genericPoints.ofComponent C).1
  let y := D.subschemeι η
  have spec : y ⤳ D.subschemeι z := Specializes.map
    ((genericPoints.isGenericPoint_ofComponent C).specializes (show z ∈ C.1 from mem_irreducibleComponent)) D.subschemeι.continuous
  let P := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))
  have supp : (P.support : Set X) = closure ({y} : Set X) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  letI : IsReduced P.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  letI : IrreducibleSpace P.subscheme := Subtype.irreducibleSpace (isIrreducible_singleton (x := y)).closure
  have localDim : ringKrullDim (X.presheaf.stalk y) = 1 :=
    ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor D cartier η
      ⟨C, genericPoints.isGenericPoint_ofComponent C⟩
  have formula := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X s y
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s y, hd,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k X s y, localDim] at formula
  have hxP : D.subschemeι z ∈ (P.support : Set X) := by
    rw [supp]
    exact spec.mem_closure
  refine ⟨P, isIntegral_of_irreducibleSpace_of_isReduced _, ?_, hxP, ?_⟩
  · change topologicalKrullDim (closure ({y} : Set X)) = 2
    exact ENat.WithBot.add_one_cancel.mp (show _ + 1 = (2 : WithBot ℕ∞) + 1 from formula.symm)
  · rw [supp]
    apply closure_minimal (Set.singleton_subset_iff.mpr ?_) D.support.isClosed
    rw [← D.range_subschemeι]
    exact Set.mem_range_self η

/-- Any linear subsystem of dimension at least two has a nonzero member through each
closed point, over the given ground field. -/
theorem pencilMemberThroughClosedPoint {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (V : Submodule k (globalSectionsOverField k s H)) (dim : 2 ≤ Module.finrank k V)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ v : globalSectionsOverField k s H, v ∈ V ∧ v ≠ 0 ∧ x ∈ (zeroScheme X H v).support := by
  let p := pointOfClosedPoint s x hx
  have triangle : p ≫ s = 𝟙 _ := pointOfClosedPoint_comp s x hx
  let Z := Spec (.of k)
  let L := (Scheme.Modules.pullback p).obj H
  letI : Stacks.Ample.IsInvertibleModule Z L := isInvertible_pullbackObj p H
  letI : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 ‹Stacks.Ample.IsInvertibleModule Z L›
  obtain ⟨e⟩ := Stacks.SheafOfModules.nonempty_iso_unit_of_discreteTopology Z L
  haveI : IsProper (p ≫ s) := by rw [triangle]; infer_instance
  have one : Module.finrank k (globalSectionsOverField k (p ≫ s) L) = 1 :=
    (finrank_globalSectionsOverField k (p ≫ s) L).trans
      ((finrank_cohomologyOverField_eq_of_iso k (p ≫ s) e 0).trans (recognitionConstantRank (p ≫ s)))
  let f := (recognitionRestriction s H p).comp V.subtype
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k (p ≫ s) L) (by omega)
  have notinj : ¬ Function.Injective f := by
    intro inj
    have le : Module.finrank k V ≤ Module.finrank k (globalSectionsOverField k (p ≫ s) L) :=
      LinearMap.finrank_le_finrank_of_injective inj
    omega
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker f ≠ ⊥ from fun h => notinj (LinearMap.ker_eq_bot.mp h))
  refine ⟨v.1, v.2, fun h => hn (Subtype.ext h), ?_⟩
  have fz : f v = 0 := LinearMap.mem_ker.mp hv
  have van : pullbackGlobalSections p H v.1 = 0 :=
    (pullbackGlobalSections_eq_pullbackSectionTop p H v.1).trans fz
  obtain ⟨j, hj⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H v.1 p).mp van
  let d := zeroScheme X H (v.1 : Γ(H, ⊤))
  change x ∈ (d.support : Set X)
  rw [← d.range_subschemeι]
  refine ⟨j (IsLocalRing.closedPoint k), ?_⟩
  change (j ≫ (zeroScheme X H v.1).subschemeι) (IsLocalRing.closedPoint k) = x
  rw [hj]
  exact pointOfClosedPoint_apply _ _ _ _

/-- Integral surfaces in members of a specified linear subsystem, as actual closed subschemes. -/
def pencilSurfaces {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (V : Submodule k (globalSectionsOverField k s H)) : Set X.IdealSheafData :=
  {P | IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2 ∧
    ∃ v : globalSectionsOverField k s H, v ∈ V ∧ v ≠ 0 ∧
      (P.support : Set X) ⊆ (zeroScheme X H v).support}

/-- Even a pencil in the original polarization has infinitely many distinct surface
components as its members vary. The linear system may have common base points. -/
theorem pencilSurfaces_infinite {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (V : Submodule k (globalSectionsOverField k s H)) (dim : 2 ≤ Module.finrank k V) :
    (pencilSurfaces s H V).Infinite := by
  intro finite
  let A := pencilSurfaces s H V
  let B := ⋃ P ∈ A, (P.support : Set X)
  have cl : IsClosed B := finite.isClosed_biUnion (fun P _ => P.support.isClosed)
  have effective (v : globalSectionsOverField k s H) (hv : v ≠ 0) :
      Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X H v) := by
    let t := Stacks.PresheafOfModules.sectionOfTop H.val (v : Γ(H, ⊤))
    have eqt : t.eval (op ⊤) = v := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
    rw [← eqt]
    exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2
      (isRegularSection_of_eval_top_ne_zero H t (by rwa [eqt]))
  have nB : genericPoint X ∉ B := by
    rintro mem
    obtain ⟨P, Pmem, inc⟩ := Set.mem_iUnion₂.mp mem
    obtain ⟨_, _, v, _, hv, sub⟩ := Pmem
    exact genericPoint_notMem_supportSet_of_isEffectiveCartierDivisor (effective v hv) (sub inc)
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x, hx, closed⟩ := nonempty_inter_closedPoints (show Bᶜ.Nonempty from ⟨_, nB⟩)
    cl.isOpen_compl.isLocallyClosed
  obtain ⟨v, inV, hv, member⟩ := pencilMemberThroughClosedPoint s H V dim x closed
  obtain ⟨P, prime, two, px, subset⟩ := exists_member_surface_through s hd _ (effective v hv) x member
  exact hx (Set.mem_iUnion₂.mpr ⟨P, ⟨prime, two, v, inV, hv, subset⟩, px⟩)

@[instance_reducible] noncomputable local instance pencilMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Every pencil has a member with an actual integral surface component on which at
least two independent sections of the full fundamental system remain independent. -/
theorem generationExistsMovingSurface {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (V : Submodule k (globalSectionsOverField k s H)) (dim : 2 ≤ Module.finrank k V) :
    ∃ P ∈ pencilSurfaces s H V, 2 ≤ Module.finrank k (LinearMap.range (recognitionRestriction s H P.subschemeι)) := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let e := Set.Infinite.natEmbedding (pencilSurfaces s H V) (pencilSurfaces_infinite s hd H V dim)
  let P (i : Fin 4) := (e i.val).1
  obtain ⟨i, hi⟩ := generationFourSurfaces s hd H ample square cube P
    (fun a b eq => Fin.ext (e.injective (Subtype.ext eq)))
    (fun i => (e i.val).2.1) (fun i => (e i.val).2.2.1)
  exact ⟨P i, (e i.val).2, hi⟩

end FanoThreefolds

end

/-! ## Connectedness and prime factors of members -/

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance primeFactorMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)

include hd ample square in
/-- Every fundamental member is connected on its full scheme structure. -/
theorem generationMemberConnected (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.2 t) :
    ConnectedSpace (zeroScheme X H (t.eval (op ⊤))).subscheme := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let f := D.subschemeι ≫ s
  letI : IsProper f := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : Algebra k Γ(D.subscheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have dim : Module.finrank k Γ(D.subscheme, ⊤) = 1 :=
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k f).symm.trans
      (recognitionMemberStructureLow s hd H ample square t reg).1
  letI : Nontrivial Γ(D.subscheme, ⊤) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  haveI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(algebraMap k Γ(D.subscheme, ⊤)).injective, fun x => ?_⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one dim (one_ne_zero : (1 : Γ(D.subscheme, ⊤)) ≠ 0) x
    refine ⟨c, ?_⟩
    change (algebraMap k Γ(D.subscheme, ⊤)) c = x
    simpa only [Algebra.smul_def, mul_one] using hc
  exact connectedSpace_of_isIso_globalSections k f

include hd ample square in
/-- Both nonempty parts in any factorisation of a member meet on the original scheme. -/
theorem generationMemberFactorsMeet (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.2 t)
    (B M : X.IdealSheafData) (eqn : zeroScheme X H (t.eval (op ⊤)) = B * M)
    (b : (B.support : Set X).Nonempty) (m : (M.support : Set X).Nonempty) :
    ((B.support : Set X) ∩ M.support).Nonempty := by
  let D := zeroScheme X H (t.eval (op ⊤))
  letI : ConnectedSpace D.subscheme := generationMemberConnected s hd H ample square t reg
  have conn := isPreconnected_range D.subschemeι.continuous
  have eqsupp : Set.range D.subschemeι = (B.support : Set X) ∪ M.support := by
    rw [D.range_subschemeι, show D = B * M from eqn, Scheme.IdealSheafData.support_mul, Closeds.coe_sup]
  rw [eqsupp] at conn
  obtain ⟨x, _, hx⟩ := isPreconnected_closed_iff.mp conn B.support M.support
    B.support.isClosed M.support.isClosed (fun _ h => h)
    (b.mono (fun _ h => ⟨Or.inl h, h⟩)) (m.mono (fun _ h => ⟨Or.inr h, h⟩))
  exact ⟨x, hx⟩

/-- On a smooth proper scheme every effective Cartier member is the actual ideal-sheaf
product of powers of finitely many integral effective Cartier divisors. -/
theorem generationMemberPrimeFactors {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] [IsProper s] (D : X.IdealSheafData)
    (eff : Stacks.Divisors.IsEffectiveCartierDivisor D) :
    ∃ a : {P : X.IdealSheafData // IsIntegral P.subscheme ∧ Stacks.Divisors.IsEffectiveCartierDivisor P} →₀ ℕ,
      D = a.prod (fun P n => P.val ^ n) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  have reg : IsRegular X := (isRegular_iff_regular_stalks X).2
    ⟨inferInstance, isRegularLocalRing_stalk_of_smooth_over_field s⟩
  obtain ⟨S, prime, cover⟩ := exists_integral_effectiveCartierDivisors_cover_supportSet D eff (.inr reg)
  apply exists_finsupp_eq_prod_of_support_cover D eff Subtype.val (fun P => P.2)
  intro x hx
  obtain ⟨J, hJ, hxJ⟩ := cover x hx
  exact ⟨⟨J, prime J hJ⟩, hxJ⟩

include hd ample square cube in
/-- For the intrinsic cubic polarization an irreducible member is automatically integral,
including its scheme structure. Its cube rules out multiplicity greater than one. -/
theorem generationMemberIntegral_of_irreducible (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    IrreducibleSpace D.subscheme → IsIntegral D.subscheme := by
  intro D hirr
  letI : IrreducibleSpace D.subscheme := hirr
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  have first := recognitionFundamentalMemberRestriction s hd H ample square cube t ht
  have reg : IsRegular X := (isRegular_iff_regular_stalks X).2
    ⟨inferInstance, isRegularLocalRing_stalk_of_smooth_over_field s⟩
  obtain ⟨S, prime, cover⟩ := exists_integral_effectiveCartierDivisors_cover_supportSet D first.2.1 (.inr reg)
  let η := genericPoint D.subscheme
  have inside : D.subschemeι η ∈ D.supportSet := η.2
  obtain ⟨P, hP, hηP⟩ := cover _ inside
  letI : Stacks.Divisors.IsEffectiveCartierDivisor P := (prime P hP).2
  have subset : D.supportSet ⊆ P.supportSet := by
    intro x hx
    let z : D.subscheme := ⟨x, hx⟩
    exact ((genericPoint_specializes z).map D.subschemeι.continuous).mem_closed P.isClosed_supportSet hηP
  obtain ⟨n, hn⟩ := exists_pow_eq_of_supportSet_subset D P first.2.1 (prime P hP).1 inferInstance subset
  have le : n ≤ 1 := by
    by_contra! two
    exact generationMember_ne_power s hd.le H cube t first.1 P n (by omega) hn
  cases n with
  | zero =>
    have empty : D = ⊤ := hn.trans ((pow_zero P).trans Scheme.IdealSheafData.one_eq_top)
    have h : (D.support : Set X).Nonempty := ⟨_, inside⟩
    simp [empty] at h
  | succ n =>
    have n0 : n = 0 := by omega
    subst n
    have same : D = P := hn.trans (pow_one P)
    exact same.symm ▸ (prime P hP).1

include hd ample square cube in
/-- From one topologically irreducible member the original system supplies a regular
second section on its full scheme structure. -/
theorem generationRegularSecond_of_irreducibleMember (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    IrreducibleSpace D.subscheme → ∃ b : Γ(H, ⊤),
      IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2
        (Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)) := by
  intro D G hirr
  letI : IsIntegral D.subscheme := generationMemberIntegral_of_irreducible s hd H ample square cube t ht hirr
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have first := recognitionFundamentalMemberRestriction s hd H ample square cube t ht
  have rk : Module.finrank k (globalSectionsOverField k (D.subschemeι ≫ s) G) = 4 := first.2.2.2
  letI : Nontrivial (globalSectionsOverField k (D.subschemeι ≫ s) G) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : globalSectionsOverField k (D.subschemeι ≫ s) G)
  obtain ⟨b, eqb⟩ := first.2.2.1 (v : Γ(G, ⊤))
  refine ⟨b, isRegularSection_of_eval_top_ne_zero G _ ?_⟩
  exact fun h => hv (eqb.symm.trans ((Stacks.SheafOfModules.sectionsOfTop_eval_top G _).symm.trans h))

end FanoThreefolds

end

/-! ## Removing the common part of a basis -/

section


open AlgebraicGeometry CategoryTheory MMP.Mori Opposite

namespace FanoThreefolds

universe u

/-- Subtracting the componentwise minimum of the zero divisors of a spanning
family leaves exactly the same rational functions as global sections. Each
prime is absent from at least one of the residual zero divisors. -/
theorem movingFixedBasis_subtract {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral X] [CompactSpace X] {ι : Type*} [Finite ι] [Nonempty ι]
    (D : Divisor X) (t : ι → D.divisorialSubmodule ⊤) (hn : ∀ i, t i ≠ 0)
    (hspan : Submodule.span Γ(X, ⊤) (Set.range fun i => (t i).1) = D.divisorialSubmodule ⊤) :
    ∃ (F : Divisor X) (f : ι → (RationalFunctions X)ˣ), 0 ≤ F ∧
      (∀ i, (f i : RationalFunctions X) = rationalFunctionsPresheafTopEquiv X (t i).1) ∧
      (∀ i, F ≤ principalDivisor (f i) + D) ∧
      (∀ P : MMP.Mori.PrimeDivisor X, ∃ i, (principalDivisor (f i) + D - F) P = 0) ∧
      (D - F).divisorialSubmodule ⊤ = D.divisorialSubmodule ⊤ := by
  classical
  let φ (i : ι) : RationalFunctions X := rationalFunctionsPresheafTopEquiv X (t i).1
  have hu (i : ι) : IsUnit (φ i) := by
    let e := rationalFunctionsEquivFunctionField X
    have h : e (φ i) ≠ 0 := by
      intro h0
      apply hn i
      apply Subtype.ext
      apply (rationalFunctionsPresheafTopEquiv X).injective
      apply e.injective
      change e (φ i) = e ((rationalFunctionsPresheafTopEquiv X) 0)
      simpa only [map_zero] using h0
    simpa using (isUnit_iff_ne_zero.mpr h).map e.symm
  let f (i : ι) := (hu i).unit
  have hf (i : ι) : (f i : RationalFunctions X) = φ i := (hu i).unit_spec
  let Z (i : ι) : Divisor X := principalDivisor (f i) + D
  have val (i : ι) (P : MMP.Mori.PrimeDivisor X) : Z i P = P.ord (f i) + D P := by
    change (principalDivisor (f i)).coeff P + D P = _
    rw [coeff_principalDivisor]
  have hZ (i : ι) (P : MMP.Mori.PrimeDivisor X) : 0 ≤ Z i P := by
    have hmem : (P.support ∩ (⊤ : X.Opens)).Nonempty :=
      ⟨P.genericPoint, by rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl, trivial⟩
    have hc : (f i : RationalFunctions X) P.component = (t i).1 ⟨P.component, trivial⟩ :=
      congrFun (hf i) P.component
    have hunit := (Pi.isUnit_iff.mp (f i).isUnit) P.component
    rcases (t i).2 P hmem with hz | hv
    · exact False.elim (hunit.ne_zero (hc.trans hz))
    · rw [← hc, P.valuation_component, WithZero.exp_le_exp] at hv
      change -D P ≤ P.ord (f i) at hv
      rw [val]; omega
  choose m hm using fun P : MMP.Mori.PrimeDivisor X => Finite.exists_min (fun i : ι => Z i P)
  let i₀ : ι := Classical.arbitrary ι
  let F : Divisor X := Finsupp.onFinset (Z i₀).support (fun P => Z (m P) P) (by
    intro P hP
    apply Finsupp.mem_support_iff.mpr
    have hlo := hZ (m P) P
    have hle := hm P i₀
    omega)
  have hF (P : MMP.Mori.PrimeDivisor X) : F P = Z (m P) P := Finsupp.onFinset_apply
  have nonneg : 0 ≤ F := fun P => (hF P).symm ▸ hZ (m P) P
  have lower (i : ι) (P : MMP.Mori.PrimeDivisor X) : F P ≤ Z i P := (hF P).trans_le (hm P i)
  refine ⟨F, f, nonneg, hf, lower, fun P => ⟨m P, ?_⟩, le_antisymm ?_ ?_⟩
  · change Z (m P) P - F P = 0
    rw [hF, sub_self]
  · exact Divisor.divisorialSubmodule_mono (sub_le_self D nonneg) ⊤
  · rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩ P _
    have h := lower i P
    rw [val] at h
    have hc : (f i : RationalFunctions X) P.component = (t i).1 ⟨P.component, trivial⟩ :=
      congrFun (hf i) P.component
    apply Or.inr
    change WithZero.exp (-(D P - F P)) ≤ P.valuation ((t i).1 ⟨P.component, trivial⟩)
    exact ((WithZero.exp_le_exp.mpr (show -(D P - F P) ≤ P.ord (f i) by omega)).trans_eq
      (P.valuation_component (f i)).symm).trans_eq (congrArg P.valuation hc)

end FanoThreefolds

end
