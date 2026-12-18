import FanoThreefolds.IntrinsicGeneration
import FanoThreefolds.RecognitionSectionsIntersection
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import FanoThreefolds.RecognitionReduction

section


open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.ProjectiveFromSections (GeneratesStalks)
universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] recognitionDivisorInvertible

/-- Every section of an ample line bundle on a proper integral surface vanishes
somewhere. The nonzero section case follows from its positive numerical square. -/
theorem fixedAmpleSurface_zero {k : Type u} [Field k] {P : Scheme.{u}} [IsIntegral P]
    (p : P ⟶ Spec (.of k)) [IsProper p] (d : topologicalKrullDim P = 2)
    (G : P.Modules) [hG : Stacks.Ample.IsInvertibleModule P G] (ample : Scheme.Modules.IsAmple P G)
    (v : Γ(G, ⊤)) (hv : v ≠ 0) : ((zeroScheme P G v).support : Set P).Nonempty := by
  by_contra! empty
  let t := Stacks.SheafOfModules.sectionsOfTop G v
  have ht := Stacks.SheafOfModules.sectionsOfTop_eval_top G v
  have z : (zeroScheme P G (t.eval (op ⊤))).supportSet = ∅ := by rwa [show t.eval (op ⊤) = v from ht]
  obtain ⟨e⟩ := nonempty_unit_iso_of_supportSet_zeroScheme_eq_empty G t (ht.trans_ne hv) z
  have hzero : P.picardClass G hG = 0 := (P.picardClass_eq_zero_iff G hG).2 ⟨e.symm⟩
  let q := picardIntersection k p (𝟙 P) 2 d.le
  have hg := picardIntersection_picardClass k p (𝟙 P) 2 d.le (fun _ => G)
  have pos := intersectionNumber_pos k p (𝟙 P) 2 d (fun _ => G) (fun _ => ample)
  change q (fun _ => P.picardClass G hG) = _ at hg
  rw [hzero] at hg
  have zero : q (fun _ => 0) = 0 := q.map_coord_zero (i := (0 : Fin 2)) rfl
  omega

/-- A generating system of an ample polarization on X must keep at least
two independent sections on each integral closed surface. -/
theorem fixedSurfaceRank_of_generates {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (gen : GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)))
    (P : X.IdealSheafData) [IsIntegral P.subscheme] (dim : topologicalKrullDim P.subscheme = 2) :
    2 ≤ Module.finrank k (LinearMap.range (recognitionRestriction s H P.subschemeι)) := by
  classical
  let i := P.subschemeι
  let q := i ≫ s
  let G := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule P.subscheme G := isInvertible_pullbackObj _ _
  let d := recognitionRestriction s H i
  have nonvanishing (x : P.subscheme) : ∃ w : globalSectionsOverField k s H,
      x ∈ Stacks.NonvanishingOpen.nonvanishingOpen P.subscheme G (d w) := by
    obtain ⟨w,hw⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks _ gen (i x)
    refine ⟨w, ?_⟩
    change x ∈ Stacks.NonvanishingOpen.nonvanishingOpen P.subscheme G (pullbackSectionTop i H w)
    rw [← pullbackGlobalSections_eq_pullbackSectionTop,
      Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact hw
  obtain ⟨v,hv⟩ := nonvanishing (genericPoint P.subscheme)
  have nz : d v ≠ 0 := by
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hv
    intro eq
    let x := genericPoint P.subscheme
    have zero : (G.presheaf.Γgerm x).hom (d v) = 0 :=
      (congrArg (fun z : Γ(G, ⊤) => (G.presheaf.Γgerm x).hom z) eq).trans
        (map_zero (G.presheaf.Γgerm x).hom)
    exact hv (Eq.mpr (congrArg (· ∈ Stacks.ModuleStalk.maximalSmul G x) zero) (Submodule.zero_mem _))
  let a := d.rangeRestrict v
  have an : a ≠ 0 := fun eq => nz (congrArg Subtype.val eq)
  letI : G.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k q G
  letI := recognitionSectionsFinite q G
  letI : Nontrivial (LinearMap.range d) := ⟨⟨a,0,an⟩⟩
  have rank : 0 < Module.finrank k (LinearMap.range d) := Module.finrank_pos
  change 2 ≤ Module.finrank k (LinearMap.range d)
  by_contra! small
  have dimR : Module.finrank k (LinearMap.range d) = 1 := by omega
  obtain ⟨x,hx⟩ := fixedAmpleSurface_zero q dim G (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i H ample) (d v) nz
  obtain ⟨w,hw⟩ := nonvanishing x
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one dimR an (d.rangeRestrict w)
  have he : c • d v = d w := congrArg Subtype.val hc
  have notnv : x ∉ Stacks.NonvanishingOpen.nonvanishingOpen P.subscheme G (d v) :=
    fun yes => (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme G (d v) x).1 yes hx
  rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hw notnv
  have mem := not_not.mp notnv
  apply hw
  have scalar_mem (scalar : Γ(P.subscheme, ⊤)) (z : Γ(G, ⊤))
      (h : (G.presheaf.Γgerm x).hom z ∈ Stacks.ModuleStalk.maximalSmul G x) :
      (G.presheaf.Γgerm x).hom (scalar • z) ∈ Stacks.ModuleStalk.maximalSmul G x :=
    Eq.mpr (congrArg (· ∈ Stacks.ModuleStalk.maximalSmul G x)
      (Stacks.ModuleStalk.Γgerm_smul G x scalar z)) (Submodule.smul_mem _ _ h)
  exact he ▸ scalar_mem (((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ (by simp)).hom c) (d v) mem

/-- For an unseparated length-two test, some section in its kernel remains
nonzero on each prescribed integral surface. -/
theorem fixedTest_kernelMoves {k : Type u} [Field k] {X Z : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (r : Z ⟶ X) [IsClosedImmersion r]
    (degree : IsZeroDimensionalOfDegree (r ≫ s) 2) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (gen : GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)))
    (fail : ¬Function.Surjective (recognitionRestriction s H r))
    (P : X.IdealSheafData) [IsIntegral P.subscheme] (dim : topologicalKrullDim P.subscheme = 2) :
    ∃ v ∈ LinearMap.ker (recognitionRestriction s H r), recognitionRestriction s H P.subschemeι v ≠ 0 := by
  let a := recognitionRestriction s H r
  let b := recognitionRestriction s H P.subschemeι
  let G := (Scheme.Modules.pullback r).obj H
  letI : Stacks.Ample.IsInvertibleModule Z G := isInvertible_pullbackObj _ _
  letI : H.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s H
  letI := recognitionSectionsFinite s H
  have dimZ := recognitionPairSectionRank (r ≫ s) G degree
  letI : Module.Finite k (globalSectionsOverField k (r ≫ s) G) := Module.finite_of_finrank_pos (R := k) (by omega)
  have small : Module.finrank k (LinearMap.range a) < 2 := by
    have hh := Submodule.finrank_le (LinearMap.range a)
    by_contra! h
    have eq : LinearMap.range a = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm hh (dimZ.le.trans h))
    exact fail (LinearMap.range_eq_top.mp eq)
  have big := fixedSurfaceRank_of_generates s H ample gen P dim
  by_contra! van
  have incl : LinearMap.ker a ≤ LinearMap.ker b := fun v hv => van v hv
  have cmp := Submodule.finrank_mono incl
  have aa := a.finrank_range_add_finrank_ker
  have bb := b.finrank_range_add_finrank_ker
  change 2 ≤ Module.finrank k (LinearMap.range b) at big
  omega

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] recognitionDivisorInvertible

/-- If a section vanishes on a test, its restriction to any intermediate
factor still vanishes on the same test, including scheme-theoretic nilpotents. -/
private theorem fixedTest_pullback_vanish {X D Z : Scheme.{u}}
    (g : Z ⟶ D) (i : D ⟶ X) (H : X.Modules) (b : Γ(H, ⊤))
    (vanish : pullbackGlobalSections (g ≫ i) H b = 0) :
    pullbackGlobalSections g ((Scheme.Modules.pullback i).obj H) (pullbackGlobalSections i H b) = 0 := by
  apply pullbackGlobalSections_injective_pullbackComp g i H
  exact (congrArg (fun h => h b) (pullbackGlobalSections_comp_hom g i H)).trans
    (vanish.trans (map_zero (((Scheme.Modules.pullbackComp g i).hom.app H).app ⊤).hom).symm)

private theorem fixedTest_top_to_global {X Y : Scheme.{u}} (i : Y ⟶ X) (H : X.Modules)
    (sur : Function.Surjective (pullbackSectionTop i H)) : Function.Surjective (pullbackGlobalSections i H) := by
  intro v
  obtain ⟨u,h⟩ := sur v
  exact ⟨u,(pullbackGlobalSections_eq_pullbackSectionTop i H u).trans h⟩

/-- If the first and second equations vanish on a closed degree-two test, it
factors as a closed immersion into their successive zero scheme. Separation on
that curve and lifting both restrictions imply separation of the original test. -/
theorem fixedTestFactor_of_pair {k : Type u} [Field k] {X Z : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (r : Z ⟶ X) [hr : IsClosedImmersion r] (degree : IsZeroDimensionalOfDegree (r ≫ s) 2)
    (a b : Γ(H, ⊤)) (ha : pullbackSectionTop r H a = 0) (hb : pullbackSectionTop r H b = 0) :
    let D := zeroScheme X H a
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    ∀ (z : G.sections), z.eval (op ⊤) = pullbackGlobalSections i H b →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      SurjectsOnDegreeTwo (j ≫ i ≫ s) ((Scheme.Modules.pullback j).obj G) →
      Function.Surjective (pullbackGlobalSections i H) →
      Function.Surjective (pullbackGlobalSections j G) → Function.Surjective (pullbackSectionTop r H) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C j sep liftD liftC
  obtain ⟨g, hg⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H a r).mp
    ((pullbackGlobalSections_eq_pullbackSectionTop r H a).trans ha)
  change g ≫ i = r at hg
  letI : IsClosedImmersion (g ≫ i) := hg.symm ▸ hr
  letI : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g i
  have bg : pullbackGlobalSections (g ≫ i) H b = 0 := by
    rw [hg]; exact (pullbackGlobalSections_eq_pullbackSectionTop r H b).trans hb
  have zg : pullbackGlobalSections g G (z.eval (op ⊤)) = 0 :=
    (congrArg (fun c => pullbackGlobalSections g G c) hz).trans (fixedTest_pullback_vanish g i H b bg)
  obtain ⟨h, hh⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme D.subscheme G _ g).mp zg
  change h ≫ j = g at hh
  letI : IsClosedImmersion (h ≫ j) := hh.symm ▸ ‹IsClosedImmersion g›
  have hc := IsClosedImmersion.of_comp_isClosedImmersion h j
  have len : IsZeroDimensionalOfDegree (h ≫ j ≫ i ≫ s) 2 := by
    simpa only [← Category.assoc, hh, hg] using degree
  have surH := fixedTest_top_to_global h _ (sep Z h hc len)
  have surG := recognitionCompositeRestrictionSurjective j h G (surH.comp liftC)
  rw [hh] at surG
  rw [← hg]
  exact recognitionCompositeRestrictionSurjective i g H ((fixedTest_top_to_global g G surG).comp liftD)

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance fixedTestFactorIntrinsicMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] recognitionDivisorInvertible

/-- A degree-two test through which a regular pair of fundamental members
passes is separated by the actual polarization of the intrinsic threefold. -/
theorem fixedTestFactor_regularPair {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Z : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (r : Z ⟶ X) [IsClosedImmersion r] (degree : IsZeroDimensionalOfDegree (r ≫ s) 2)
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) (ha : pullbackSectionTop r H (t.eval (op ⊤)) = 0)
    (b : Γ(H, ⊤)) (hb : pullbackSectionTop r H b = 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
    IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2 z →
      Function.Surjective (pullbackSectionTop r H) := by
  intro D G z reg
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have first := recognitionFundamentalMemberRestriction s hd H ample sq cube t ht
  have both := recognitionFundamentalIntersectionRestriction s hd H ample sq cube t ht z reg
  exact fixedTestFactor_of_pair s H r degree (t.eval (op ⊤)) b ha hb z
    (Stacks.SheafOfModules.sectionsOfTop_eval_top G _) (fixedRegularPair_separates s hd H ample sq cube t ht z reg)
    first.2.2.1 both.2.1.of_comp

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- A subsystem nonzero on every integral surface has a member regular on
any effective Cartier divisor of the smooth threefold, even if it is nonreduced. -/
theorem fixedSubsystem_regularSection {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [IsProper s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (V : Submodule k (globalSectionsOverField k s M))
    (moves : ∀ P : X.IdealSheafData, IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
      ∃ a ∈ V, recognitionRestriction s M P.subschemeι a ≠ 0)
    (D : X.IdealSheafData) (cart : Stacks.Divisors.IsEffectiveCartierDivisor D) :
    ∃ b ∈ V, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2
      (Stacks.SheafOfModules.sectionsOfTop ((Scheme.Modules.pullback D.subschemeι).obj M)
        (pullbackGlobalSections D.subschemeι M b)) := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace D.subschemeι
  letI : IsNoetherian D.subscheme := ⟨⟩
  have fin : (genericPoints D.subscheme).Finite := by
    rw [← generationMemberAssociated s D cart]
    exact Stacks.Divisors.finite_schemeAssociatedPoints D.subscheme
  letI : Finite (genericPoints D.subscheme) := fin.to_subtype
  let P (z : genericPoints D.subscheme) :=
    Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({D.subschemeι z.1} : Set X))
  have prime (z : genericPoints D.subscheme) : IsIntegral (P z).subscheme ∧ topologicalKrullDim (P z).subscheme = 2 :=
    fixedCartier_genericSurface s hd D cart _ z.2
  let K (z : genericPoints D.subscheme) := LinearMap.ker ((recognitionRestriction s M (P z).subschemeι).comp V.subtype)
  have proper (z : genericPoints D.subscheme) : K z ≠ ⊤ := by
    obtain ⟨a, mem, ha⟩ := moves (P z) (prime z).1 (prime z).2
    intro top
    have ha' : (⟨a,mem⟩ : V) ∈ K z := top ▸ Submodule.mem_top
    exact ha ha'
  obtain ⟨b,hb⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K proper
  refine ⟨b.1, b.2, fixedRegularPullback_of_avoids_generic s D cart M b.1 ?_⟩
  intro z hz
  let p : genericPoints D.subscheme := ⟨z,hz⟩
  letI : IsIntegral (P p).subscheme := (prime p).1
  have nonzero : pullbackGlobalSections (P p).subschemeι M b.1 ≠ 0 := by
    exact (pullbackGlobalSections_eq_pullbackSectionTop (P p).subschemeι M b.1).trans_ne
      (show recognitionRestriction s M (P p).subschemeι b.1 ≠ 0 from hb p)
  have h := fixedPrime_nonvanishing (P p) M b.1 nonzero
  have eq : (P p).subschemeι (genericPoint (P p).subscheme) = D.subschemeι z :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure _
  rwa [eq] at h

@[instance_reducible] noncomputable local instance fixedRecognitionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The complete fundamental system separates every scheme of length two,
including a tangent vector at a single point. -/
theorem intrinsicCubicSeparation_proved : IntrinsicCubicSeparationStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample sq cube Z r hr degree
  letI := hr
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  by_contra fail
  let V := LinearMap.ker (recognitionRestriction s H r)
  have big := (recognitionPairKernel s hd H ample sq cube r degree).1
  have pos : 0 < Module.finrank k V := (by decide : 0 < 3).trans_le big
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos pos
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  have an : a.1 ≠ 0 := fun eq => ha (Subtype.ext eq)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a.1 : Γ(H, ⊤))
  have ht : t.eval (op ⊤) = a.1 := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  let D := zeroScheme X H (t.eval (op ⊤))
  have eff := (recognitionFundamentalMemberRestriction s hd H ample sq cube t (ht.trans_ne an)).2.1
  have gen := intrinsicCubicGlobalGeneration_proved k X s hd H ample sq cube
  obtain ⟨b,hb,reg⟩ := fixedSubsystem_regularSection s hd H V
    (fun P hint dim => @fixedTest_kernelMoves k _ X Z s _ r hr degree H _ ample gen fail P hint dim) D eff
  exact fail (fixedTestFactor_regularPair s hd H ample sq cube r degree t (ht.trans_ne an)
    (by rw [ht]; exact a.2) b hb reg)

/-- Intrinsic recognition of the original polarized threefold as a cubic in
polynomial projective four-space, using its actual complete linear system. -/
theorem intrinsicCubicRecognitionStatement_proved : IntrinsicCubicRecognitionStatement.{u} :=
  intrinsicCubicRecognition_of_degreeTwoSeparation intrinsicCubicSeparation_proved

end FanoThreefolds

end
