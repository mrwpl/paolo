import FanoThreefolds.GenerationMembers
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.DualizingSheafDegree
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
import FanoThreefolds.PanelEGenusTwoBaseCurves
import FanoThreefolds.GenerationSectionCurves
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every generic point of a connected closed curve of dimension one maps to the
generic point of a reduced integral closed curve on the ambient scheme. -/
private theorem originalCurveThroughGeneric {C X : Scheme.{u}} (i : C ⟶ X) [IsClosedImmersion i]
    [IsNoetherian C] [ConnectedSpace C] (dim : topologicalKrullDim C = 1)
    (x : C) (hx : x ∈ genericPoints C) :
    ∃ B : X.IdealSheafData, IsIntegral B.subscheme ∧ topologicalKrullDim B.subscheme = 1 ∧
      (B.support : Set X) = closure ({i x} : Set X) := by
  let B := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({i x} : Set X))
  letI : IsReduced B.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  letI : IrreducibleSpace B.subscheme :=
    Subtype.irreducibleSpace (isIrreducible_singleton (x := i x)).closure
  have im : i '' closure ({x} : Set C) = closure ({i x} : Set X) := by
    simpa only [Set.image_singleton] using
      (i.isClosedMap.closure_image_eq_of_continuous i.continuous ({x} : Set C)).symm
  let e := (i.isEmbedding.homeomorphImage (closure ({x} : Set C))).trans (Homeomorph.setCongr im)
  have loc := (equidimensional_of_connectedSpace_of_topologicalKrullDim_eq_one dim)
    |>.topologicalKrullDim_eq_of_mem_irreducibleComponents hx
  refine ⟨B,isIntegral_of_irreducibleSpace_of_isReduced _,?_,Scheme.IdealSheafData.coe_support_vanishingIdeal _⟩
  change topologicalKrullDim (closure ({i x} : Set X)) = 1
  exact (e.isHomeomorph.topologicalKrullDim_eq _).symm.trans (loc.trans dim)

/-- In the absence of fixed integral curves, a single original section cuts a Cartier
divisor on a connected S₁ closed curve. This also applies to a nonreduced curve. -/
theorem exists_regular_original_on_closed_curve {k : Type u} [Field k] [Infinite k]
    {C S X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (i : S ⟶ X) [IsClosedImmersion i]
    (j : C ⟶ S) [IsClosedImmersion j] [hC : AlgebraicGeometry.IsNoetherian C] [ConnectedSpace C]
    (dim : topologicalKrullDim C = 1) (s1 : @HasPropertySk C hC.toIsLocallyNoetherian 1) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A]
    (mov : ∀ B : X.IdealSheafData, IsIntegral B.subscheme → topologicalKrullDim B.subscheme = 1 →
      ∃ (v : Γ(A, ⊤)) (x : X), x ∈ B.support ∧ x ∈ nonvanishingOpen X A v) :
    let G := (Scheme.Modules.pullback i).obj A
    let L := (Scheme.Modules.pullback j).obj G
    ∃ v : Γ(A, ⊤), IsRegularSection C.sheaf.obj C.ringCatSheaf.property
      (Stacks.SheafOfModules.sectionsOfTop L (pullbackGlobalSections j G (pullbackGlobalSections i A v))) := by
  classical
  letI : AlgebraicGeometry.IsLocallyNoetherian C := hC.toIsLocallyNoetherian
  let G := (Scheme.Modules.pullback i).obj A
  let L := (Scheme.Modules.pullback j).obj G
  letI : Stacks.Ample.IsInvertibleModule S G := isInvertible_pullbackObj i A
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj j G
  let γ := j ≫ i
  let ass := Stacks.Divisors.schemeAssociatedPoints C
  have generic : ass = genericPoints C := by
    apply schemeAssociatedPoints_eq_genericPoints_of_hasNoEmbeddedPoints
    let O := SheafOfModules.unit C.ringCatSheaf
    letI : O.IsCoherent := by dsimp [O]; infer_instance
    exact (hasNoEmbeddedAssociatedPoints_iff_hasPropertySk_one C O).2
      ((structureSheaf_sheafHasPropertySk_one_iff C).2 s1)
  obtain ⟨v,detect⟩ := exists_section_detecting_fixed_points s A (γ '' ass)
    ((Stacks.Divisors.finite_schemeAssociatedPoints C).image γ)
  refine ⟨v,(Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul L _).2 ?_⟩
  intro x hx
  rw [Stacks.SheafOfModules.sectionsOfTop_eval_top, ← Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff,
    Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections,
    Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
  change γ x ∈ nonvanishingOpen X A v
  obtain ⟨B,intB,dimB,supp⟩ := originalCurveThroughGeneric γ dim x (generic ▸ hx)
  obtain ⟨w,y,hy,nv⟩ := mov B intB dimB
  have spec : γ x ⤳ y := specializes_iff_mem_closure.mpr (supp ▸ hy)
  have nw := (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff X A w (γ x)).1
    (spec.mem_open (nonvanishingOpen X A w).isOpen nv)
  apply (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff X A v (γ x)).2
  exact fun bad => nw ((detect (γ x) ⟨x,hx,rfl⟩).1 bad w)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem finiteLengthTwoCut {k : Type u} [Field k] {C : Scheme.{u}}
    (q : C ⟶ Spec (.of k)) [IsProper q] (d : topologicalKrullDim C ≤ 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (deg : invertibleCurveDegree k q d L = 2) (t : L.sections)
    (reg : IsRegularSection C.sheaf.obj C.ringCatSheaf.property t) :
    let T := zeroScheme C L (t.eval (op ⊤))
    IsFinite (T.subschemeι ≫ q) ∧
      Module.finrank k (cohomologyOverField k (T.subschemeι ≫ q)
        (SheafOfModules.unit T.subscheme.ringCatSheaf) 0) = 2 := by
  let T := zeroScheme C L (t.eval (op ⊤))
  letI : Stacks.Divisors.IsEffectiveCartierDivisor T :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection C L t).2 reg
  refine ⟨isFinite_divisorSubscheme k q d T,?_⟩
  have h := invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_unit_zeroScheme k q d L t reg
  exact_mod_cast h.symm.trans deg

set_option maxHeartbeats 900000 in
/-- Three actual original anticanonical sections on a rank-one index-one Fano threefold of
volume two form successive regular cuts. Their scheme-theoretic intersection is finite over
the original field and its ring of global functions has dimension two. -/
theorem anticanonical_exists_lengthTwo_triple {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ B : X.picardGroup, X.picardClass A a = r • B} 1 →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    ∃ (t : A.sections) (b v : Γ(A,⊤)),
      IsRegularSection _ _ t ∧
      let D := zeroScheme X A (t.eval (op ⊤))
      let i := D.subschemeι
      let G := (Scheme.Modules.pullback i).obj A
      let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let L := (Scheme.Modules.pullback j).obj G
      let y := Stacks.SheafOfModules.sectionsOfTop L (pullbackGlobalSections j G (pullbackGlobalSections i A v))
      let T := zeroScheme C.subscheme L (y.eval (op ⊤))
      let p := T.subschemeι ≫ j ≫ i ≫ s
      IsRegularSection _ _ z ∧ IsRegularSection _ _ y ∧ IsFinite p ∧
        Module.finrank k (cohomologyOverField k p (SheafOfModules.unit T.subscheme.ringCatSheaf) 0) = 2 := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index volume => ?_
  obtain ⟨t,b,_,_,reg,second⟩ := exists_anticanonicalRegularPair s dim ample rho index
  refine Exists.intro t ?_
  refine Exists.intro b ?_
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let L := (Scheme.Modules.pullback j).obj G
  let q := j ≫ i ≫ s
  letI invL : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
  letI properCurve : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  letI : IsLocallyNoetherian C.subscheme := LocallyOfFiniteType.isLocallyNoetherian C.subschemeι
  letI : CompactSpace C.subscheme := QuasiCompact.compactSpace_of_compactSpace q
  letI : IsNoetherian C.subscheme := ⟨⟩
  have rz : IsRegularSection _ _ z := second.2.2.1
  have dc : topologicalKrullDim C.subscheme = 1 := second.2.2.2.1
  have cmD := cartierCutCohenMacaulay D ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg)
    (isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field s))
  have cmC := cartierCutCohenMacaulay C ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).2 rz) cmD
  have one := (anticanonicalSectionCurveRanks s dim A (Iso.refl A) ample t reg z rz).1
  change Module.finrank k (cohomologyOverField k q (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 at one
  letI := isIso_globalSections_of_finrank_cohomologyOverField_unit_zero_eq_one q one
  letI : ConnectedSpace C.subscheme := connectedSpace_of_isIso_globalSections k q
  have mov := anticanonical_noFixedCurve_of_volume_two s dim ample rho index volume
  obtain ⟨v,rv⟩ := exists_regular_original_on_closed_curve s i j dc
    ((isCohenMacaulay_iff_forall_hasPropertySk C.subscheme).1 cmC 1) A mov
  refine Exists.intro v ?_
  refine And.intro reg ?_
  let y := Stacks.SheafOfModules.sectionsOfTop L (pullbackGlobalSections j G (pullbackGlobalSections i A v))
  obtain ⟨g,deg,_,_⟩ := anticanonicalSectionCurveNumerics s dim A (Iso.refl A) ample t reg z rz dc
  have relation := anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl A) ample
  change genus q + 2 = Module.finrank k (globalSectionsOverField k s A) at g
  change invertibleCurveDegree k q dc.le L = 2*(genus q : ℤ)-2 at deg
  change selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 at volume
  have two : invertibleCurveDegree k q dc.le L = 2 := by omega
  let T : C.subscheme.IdealSheafData := zeroScheme C.subscheme L (y.eval (op ⊤))
  let p : T.subscheme ⟶ Spec (.of k) := T.subschemeι ≫ q
  let finalCut : Prop := IsFinite p ∧ Module.finrank k
    (cohomologyOverField k p (SheafOfModules.unit T.subscheme.ringCatSheaf) 0) = 2
  change IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z ∧
    IsRegularSection C.subscheme.sheaf.obj C.subscheme.ringCatSheaf.property y ∧ finalCut
  refine And.intro rz ?_
  refine And.intro rv ?_
  have finished := @finiteLengthTwoCut k _ C.subscheme q properCurve dc.le L invL two y rv
  change finalCut at finished
  exact finished

end FanoThreefolds.PanelE

end
