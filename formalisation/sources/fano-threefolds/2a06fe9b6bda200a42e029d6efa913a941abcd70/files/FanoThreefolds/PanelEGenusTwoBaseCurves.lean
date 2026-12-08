import FanoThreefolds.DegreeOneRegularPairCartier
import FanoThreefolds.DegreeOneCurvePoint
import FanoThreefolds.PanelEAnticanonicalSectionCurve
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.GlobalFunctions

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A nonzero section on a proper integral curve of degree one has only one geometric zero
as a point of the original curve. The cited zero-scheme theorem proves the stronger scheme iso. -/
private theorem curveDegreeOne_zeroSet_subsingleton {k : Type u} [Field k]
    {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k)) [IsProper f]
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (dim : topologicalKrullDim Y ≤ 1)
    (deg : invertibleCurveDegree k f dim L = 1) (v : Γ(L, ⊤)) (nv : v ≠ 0) :
    ((zeroScheme Y L v).support : Set Y).Subsingleton := by
  let t := Stacks.SheafOfModules.sectionsOfTop L v
  have ev : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top L _
  let D := zeroScheme Y L v
  letI : IsIso (D.subschemeι ≫ f) := by
    exact (congrArg (fun b : Γ(L, ⊤) => IsIso ((zeroScheme Y L b).subschemeι ≫ f)) ev).mp
      (DegreeOnePreparation.isIso_zeroScheme_of_invertibleCurveDegree_one f dim L t (ev.trans_ne nv) deg)
  have inj := (D.subschemeι ≫ f).isOpenEmbedding.injective
  intro x hx y hy
  exact congrArg D.subschemeι (inj (Subsingleton.elim ((D.subschemeι ≫ f) ⟨x,hx⟩)
    ((D.subschemeι ≫ f) ⟨y,hy⟩)))

/-- For any scheme morphism the zero set of the pulled-back invertible section is the
inverse image of its zero set. -/
theorem panelE_mem_zero_pullback {Y X : Scheme.{u}} (i : Y ⟶ X) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (v : Γ(H, ⊤)) (x : Y) :
    x ∈ (zeroScheme Y ((Scheme.Modules.pullback i).obj H) (pullbackGlobalSections i H v)).support ↔
      i x ∈ (zeroScheme X H v).support := by
  letI := isInvertible_pullbackObj i H
  classical
  have nv : x ∈ nonvanishingOpen Y ((Scheme.Modules.pullback i).obj H) (pullbackGlobalSections i H v) ↔
      i x ∈ nonvanishingOpen X H v := by
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    rfl
  exact not_iff_not.mp (((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme _ _ x).symm.trans nv).trans
    (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H v (i x)))

private theorem twoPositiveWeights {ι : Type u} [Fintype ι] [DecidableEq ι]
    (m d : ι → ℤ) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (sum : ∑ i, m i * d i = 2) (a b : ι) (hne : a ≠ b) :
    (∀ i, i = a ∨ i = b) ∧ d b = 1 := by
  have pos (i : ι) : 1 ≤ m i * d i := by have v := mul_pos (hm i) (hd i); omega
  have card : (Fintype.card ι : ℤ) ≤ 2 := calc
    _ = ∑ _i : ι, (1 : ℤ) := by simp
    _ ≤ ∑ i, m i * d i := Finset.sum_le_sum (fun i _ => pos i)
    _ = 2 := sum
  have all : ({a,b} : Finset ι) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      simpa [hne] using (show Fintype.card ι ≤ 2 by exact_mod_cast card))
  constructor
  · intro i
    have hi : i ∈ ({a,b} : Finset ι) := all.symm ▸ Finset.mem_univ i
    simpa using hi
  · rw [← all] at sum
    have notMem : a ∉ ({b} : Finset ι) := fun mem => hne (Finset.mem_singleton.mp mem)
    rw [Finset.sum_insert notMem,Finset.sum_singleton] at sum
    have lower := pos a
    have dm : d b ≤ m b * d b := by nlinarith [mul_nonneg (show 0 ≤ m b - 1 by have := hm b; omega) (hd b).le]
    have := hd b
    omega

set_option maxHeartbeats 850000 in
/-- On a connected Cartier curve of total polarized degree two on an integral surface,
a component on which a section vanishes cannot join a residual degree-one component
where that section already has a separate zero and a nonzero value. -/
theorem degreeTwoCut_component_contradiction {k : Type u} [Field k] {S : Scheme.{u}}
    [IsIntegral S] (s : S ⟶ Spec (.of k)) [IsProper s] (dimS : topologicalKrullDim S = 2)
    (G : S.Modules) [Stacks.Ample.IsInvertibleModule S G] (ample : Scheme.Modules.IsAmple S G)
    (C : S.IdealSheafData) (cart : Stacks.Divisors.IsEffectiveCartierDivisor C)
    [ConnectedSpace C.subscheme] (dimC : topologicalKrullDim C.subscheme = 1)
    (total : intersectionNumber k s C.subschemeι 1 dimC.le (fun _ => G) = 2)
    (B : S.IdealSheafData) (intB : IsIntegral B.subscheme) (dimB : topologicalKrullDim B.subscheme = 1)
    (inside : (B.support : Set S) ⊆ C.support) (v : Γ(G, ⊤))
    (fixed : (B.support : Set S) ⊆ (zeroScheme S G v).support)
    (p q : S) (hp : p ∈ C.support) (hq : q ∈ C.support) (awayP : p ∉ B.support)
    (vp : p ∈ (zeroScheme S G v).support) (vq : q ∈ nonvanishingOpen S G v) : False := by
  classical
  let F := (Scheme.Modules.pushforward C.subschemeι).obj (Stacks.Ample.unitModule C.subscheme)
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian S := ⟨⟩
  letI : F.IsCoherent := Stacks.Chow.isCoherent_pushforwardStructureSheaf C.subschemeι
  let I := TopDimIntegralSubscheme F
  letI : Finite I := finite_topDimIntegralSubscheme k s F
  letI := Fintype.ofFinite I
  have supp : _root_.SheafOfModules.supp F = (C.support : Set S) :=
    (Stacks.Chow.supp_pushforwardStructureSheaf C.subschemeι).trans C.range_subschemeι
  have dimF : topologicalKrullDim (_root_.SheafOfModules.supp F) = 1 := by
    rw [supp, ← C.range_subschemeι,topologicalKrullDim_range_eq C.subschemeι,dimC]
  let P : I := ⟨B,intB,supp.symm ▸ inside, dimB.trans dimF.symm⟩
  have cover (x : S) (hx : x ∈ C.support) : ∃ W : I, x ∈ W.1.support := by
    obtain ⟨W,intW,dimW,xW,sub⟩ := DegreeOneResume.cartierComponentThrough s 1 dimS C cart x hx
    exact ⟨⟨W,intW,supp.symm ▸ sub,dimW.trans dimF.symm⟩,xW⟩
  obtain ⟨W,pW⟩ := cover p hp
  have ne : P ≠ W := by rintro rfl; exact awayP pW
  let m (T : I) := Stacks.Chow.sheafMultiplicity F T.genericPt
  let d (T : I) := intersectionNumber k s T.1.subschemeι 1
    (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme C.subschemeι dimC T) (fun _ => G)
  have hsum := intersectionNumber_eq_sum_topDimComponents k s C.subschemeι 1 dimC (fun _ => G)
  change intersectionNumber k s C.subschemeι 1 dimC.le (fun _ => G) = ∑ᶠ T : I, m T * d T at hsum
  rw [finsum_eq_sum_of_fintype] at hsum
  obtain ⟨choice,deg⟩ := twoPositiveWeights m d (sheafMultiplicity_genericPt_pos k s F)
    (fun T => intersectionNumber_pos k s T.1.subschemeι 1 (T.property.2.2.trans dimF) _ (fun _ => ample))
    (hsum.symm.trans total) P W ne
  have union : (C.support : Set S) ⊆ (B.support : Set S) ∪ (W.1.support : Set S) := by
    intro x hx
    obtain ⟨T,xT⟩ := cover x hx
    rcases choice T with rfl | rfl
    · exact Or.inl xT
    · exact Or.inr xT
  have awayQ : q ∉ B.support := fun h =>
    (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme G v q).mp vq (fixed h)
  have qW := (union hq).resolve_left awayQ
  letI := intB
  have bpt : (B.support : Set S).Nonempty := ⟨B.subschemeι (genericPoint B.subscheme), (genericPoint B.subscheme).2⟩
  have pre : _root_.IsPreconnected (C.support : Set S) :=
    C.range_subschemeι ▸ isPreconnected_range C.subschemeι.continuous
  obtain ⟨r,_,rB,rW⟩ := isPreconnected_closed_iff.mp pre _ _ B.support.isClosed W.1.support.isClosed union
    ⟨bpt.some,inside bpt.some_mem,bpt.some_mem⟩ ⟨p,hp,pW⟩
  let j := W.1.subschemeι
  letI : IsIntegral W.1.subscheme := W.property.1
  let L := (Scheme.Modules.pullback j).obj G
  letI : Stacks.Ample.IsInvertibleModule W.1.subscheme L := isInvertible_pullbackObj j G
  let t := pullbackGlobalSections j G v
  have nz : t ≠ 0 := by
    have hq' : (⟨q,qW⟩ : W.1.subscheme) ∈ nonvanishingOpen _ L t := by
      rw [show nonvanishingOpen _ L t = j ⁻¹ᵁ nonvanishingOpen _ G v from
        Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections j G v]
      exact vq
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff] at hq'
    intro z
    exact hq' (by rw [z,map_zero]; exact Submodule.zero_mem _)
  let dW := (W.property.2.2.trans dimF).le
  have degree : invertibleCurveDegree k (j ≫ s) dW L = 1 :=
    (intersectionNumber_one_eq_invertibleCurveDegree k s j dW G).symm.trans deg
  have sing := curveDegreeOne_zeroSet_subsingleton (j ≫ s) L dW degree t nz
  have eq : (⟨p,pW⟩ : W.1.subscheme) = ⟨r,rW⟩ := sing
    ((panelE_mem_zero_pullback j G v ⟨p,pW⟩).mpr vp) ((panelE_mem_zero_pullback j G v ⟨r,rW⟩).mpr (fixed rB))
  have pr : p = r := congrArg (fun a : W.1.subscheme => j a) eq
  exact awayP ((congrArg (fun a : S => a ∈ B.support) pr).mpr rB)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem sectionThroughTwoClosedPoints {k : Type u} [Field k] [IsAlgClosed k] {S : Scheme.{u}}
    (f : S ⟶ Spec (.of k)) [IsProper f] (H : S.Modules) [Stacks.Ample.IsInvertibleModule S H]
    (three : 3 ≤ Module.finrank k (globalSectionsOverField k f H))
    (x y : S) (hx : IsClosed ({x} : Set S)) (hy : IsClosed ({y} : Set S)) :
    ∃ a : Γ(H, ⊤), a ≠ 0 ∧ x ∈ (zeroScheme S H a).support ∧ y ∈ (zeroScheme S H a).support := by
  let p := pointOfClosedPoint f x hx
  have tri : p ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hx
  let L := (Scheme.Modules.pullback p).obj H
  letI : Stacks.Ample.IsInvertibleModule _ L := isInvertible_pullbackObj p H
  letI : Stacks.SheafOfModules.IsInvertible _ _ L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 ‹Stacks.Ample.IsInvertibleModule _ L›
  obtain ⟨e⟩ := Stacks.SheafOfModules.nonempty_iso_unit_of_discreteTopology (Spec (.of k)) L
  letI : IsProper (p ≫ f) := by rw [tri]; infer_instance
  have one : Module.finrank k (globalSectionsOverField k (p ≫ f) L) = 1 :=
    (finrank_globalSectionsOverField k (p ≫ f) L).trans
     ((finrank_cohomologyOverField_eq_of_iso k (p ≫ f) e 0).trans (recognitionConstantRank (p ≫ f)))
  let r := recognitionRestriction f H p
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k f H) (by omega)
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k (p ≫ f) L) (by omega)
  have low : Module.finrank k (LinearMap.range r) ≤ 1 := (LinearMap.range r).finrank_le.trans_eq one
  have ker : 2 ≤ Module.finrank k (LinearMap.ker r) := by
    have h := r.finrank_range_add_finrank_ker
    omega
  obtain ⟨a,ha,nz,yp⟩ := pencilMemberThroughClosedPoint f H (LinearMap.ker r) ker y hy
  have ra : r a = 0 := ha
  have pulled : pullbackGlobalSections p H a = 0 :=
    (pullbackGlobalSections_eq_pullbackSectionTop p H a).trans ra
  obtain ⟨j,hj⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme S H a p).mp pulled
  let D := zeroScheme S H (a : Γ(H, ⊤))
  refine ⟨a,nz,?_,yp⟩
  change x ∈ (D.support : Set S)
  rw [← D.range_subschemeι]
  refine ⟨j (IsLocalRing.closedPoint k),?_⟩
  change (j ≫ D.subschemeι) (IsLocalRing.closedPoint k) = x
  rw [hj]
  exact pointOfClosedPoint_apply _ _ _ _

set_option maxHeartbeats 900000 in
/-- A polarized integral surface with at least three independent sections and connected
hyperplane sections of degree two has no fixed curve in its complete original system. -/
theorem degreeTwoSurface_noFixedCurve {k : Type u} [Field k] [IsAlgClosed k] {S : Scheme.{u}}
    [IsIntegral S] (f : S ⟶ Spec (.of k)) [IsProper f] (dim : topologicalKrullDim S = 2)
    (H : S.Modules) [Stacks.Ample.IsInvertibleModule S H] (ample : Scheme.Modules.IsAmple S H)
    (three : 3 ≤ Module.finrank k (globalSectionsOverField k f H))
    (cuts : ∀ (t : H.sections), IsRegularSection _ _ t →
      let C := zeroScheme S H (t.eval (op ⊤))
      ∀ dc : topologicalKrullDim C.subscheme = 1, ConnectedSpace C.subscheme ∧
        intersectionNumber k f C.subschemeι 1 dc.le (fun _ => H) = 2)
    (B : S.IdealSheafData) (intB : IsIntegral B.subscheme) (dimB : topologicalKrullDim B.subscheme = 1) :
    ∃ (v : Γ(H, ⊤)) (x : S), x ∈ B.support ∧ x ∈ nonvanishingOpen S H v := by
  classical
  by_contra! failed
  have fixed (v : Γ(H, ⊤)) : (B.support : Set S) ⊆ (zeroScheme S H v).support := by
    intro x xb
    by_contra off
    exact failed v x xb ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H v x).mpr off)
  let V := globalSectionsOverField k f H
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by change 0 < Module.finrank k (globalSectionsOverField k f H); omega)
  obtain ⟨c,hc⟩ := exists_ne (0 : V)
  have proper : Submodule.span k ({c} : Set V) ≠ ⊤ := by
    intro h
    have t : Module.finrank k (Submodule.span k ({c} : Set V)) = 1 := finrank_span_singleton hc
    rw [h,finrank_top] at t
    change Module.finrank k (globalSectionsOverField k f H) = 1 at t
    omega
  obtain ⟨a,ha⟩ := SetLike.exists_notMem_of_ne_top (Submodule.span k {c}) proper rfl
  letI : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x,xFree,xcl⟩ := nonempty_inter_closedPoints
    (show ((nonvanishingOpen S H c : Set S)).Nonempty from ⟨genericPoint S,fixedGeneric_nonvanishing H c hc⟩)
    (nonvanishingOpen S H c).isOpen.isLocallyClosed
  let p := pointOfClosedPoint f x (mem_closedPoints_iff.mp xcl)
  have ep : p (IsLocalRing.closedPoint k) = x := pointOfClosedPoint_apply _ _ _ _
  obtain ⟨b,ev⟩ := sectionRatio_at_rationalPoint f H a c p (pointOfClosedPoint_comp f x _) (ep.symm ▸ xFree)
  let v : V := a - b • c
  have vz : x ∈ (zeroScheme S H v).support := ep ▸ ev
  have nv : v ≠ 0 := by
    intro n
    exact ha (Submodule.mem_span_singleton.mpr ⟨b,(sub_eq_zero.mp n).symm⟩)
  obtain ⟨y,yFree,ycl⟩ := nonempty_inter_closedPoints
    (show ((nonvanishingOpen S H v : Set S)).Nonempty from ⟨genericPoint S,fixedGeneric_nonvanishing H v nv⟩)
    (nonvanishingOpen S H v).isOpen.isLocallyClosed
  obtain ⟨w,wn,xw,yw⟩ := sectionThroughTwoClosedPoints f H three x y (mem_closedPoints_iff.mp xcl)
    (mem_closedPoints_iff.mp ycl)
  let t := Stacks.SheafOfModules.sectionsOfTop H w
  have val : t.eval (op ⊤) = w := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have reg := isRegularSection_of_eval_top_ne_zero H t (val.trans_ne wn)
  let C := zeroScheme S H w
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor C := by
    simpa only [C,val] using (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S H t).mpr reg
  letI : Nonempty C.subscheme := ⟨⟨x,xw⟩⟩
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  have dimC := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k f C cart (d := 1) dim
  have data : ConnectedSpace C.subscheme ∧ intersectionNumber k f C.subschemeι 1 dimC.le (fun _ => H) = 2 := by
    have h := cuts t reg
    rw [val] at h
    exact h dimC
  letI := data.1
  have outside : x ∉ B.support := fun m => failed c x m xFree
  exact degreeTwoCut_component_contradiction f dim H ample C cart dimC data.2 B intB dimB
    (fixed w) v (fixed v) x y xw yw outside vz yFree

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A reduced integral closed curve supported inside a closed subscheme pulls back as an
actual reduced integral curve with the same underlying support and topological dimension. -/
private theorem curveInsideClosed {X S : Scheme.{u}} (i : S ⟶ X) [IsClosedImmersion i]
    (B : X.IdealSheafData) (intB : IsIntegral B.subscheme) (dimB : topologicalKrullDim B.subscheme = 1)
    (incl : (B.support : Set X) ⊆ Set.range i) :
    ∃ E : S.IdealSheafData, IsIntegral E.subscheme ∧ topologicalKrullDim E.subscheme = 1 ∧
      (E.support : Set S) = i ⁻¹' (B.support : Set X) := by
  letI := intB
  let U : Closeds S := ⟨i ⁻¹' (B.support : Set X),B.support.isClosed.preimage i.continuous⟩
  let E := Scheme.IdealSheafData.vanishingIdeal U
  have supp : (E.support : Set S) = i ⁻¹' (B.support : Set X) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal U
  have im : i '' (E.support : Set S) = (B.support : Set X) := by
    rw [supp]
    exact Set.image_preimage_eq_of_subset incl
  let e : (E.support : Set S) ≃ₜ (B.support : Set X) :=
    (i.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr im)
  letI : IrreducibleSpace E.subscheme := e.irreducibleSpace_iff.mpr (inferInstanceAs (IrreducibleSpace B.subscheme))
  letI : IsReduced E.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal U
  exact ⟨E,isIntegral_of_irreducibleSpace_of_isReduced _,(e.isHomeomorph.topologicalKrullDim_eq _).trans dimB,supp⟩

set_option maxHeartbeats 1000000 in
/-- On the original smooth rank-one, exact-index-one Fano threefold of anticanonical volume
two, every integral closed curve contains a point where an original anticanonical section is
nonvanishing. In particular the original complete anticanonical system has no fixed curve. -/
theorem anticanonical_noFixedCurve_of_volume_two {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A a = r • L} 1 →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    ∀ B : X.IdealSheafData, IsIntegral B.subscheme → topologicalKrullDim B.subscheme = 1 →
      ∃ (v : Γ(A, ⊤)) (x : X), x ∈ B.support ∧ x ∈ nonvanishingOpen X A v := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index volume B intB dimB => ?_
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have four : Module.finrank k (globalSectionsOverField k s A) = 4 := by
    have relation := anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl A) ample
    change selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 at volume
    omega
  obtain ⟨t,b,ht,_,reg,second⟩ := exists_anticanonicalRegularPair s dim ample rho index
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  let f := i ≫ s
  letI : IsIntegral D.subscheme := second.1
  have dimD : topologicalKrullDim D.subscheme = 2 := second.2.1
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  letI : IsProper f := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  have van := (cohomologyOverFieldIso k s (Stacks.Ample.tensorPowModuleZeroIso X A) 1).toLinearEquiv.toEquiv.subsingleton_congr.mp
    (anticanonicalIntermediateCohomology s dim A (Iso.refl A) ample 0 1 (by decide) (by decide))
  obtain ⟨lift,rank⟩ := restriction_to_regular_member s A t reg (recognitionConstantRank s) van
  change Module.finrank k (globalSectionsOverField k f G) + 1 = Module.finrank k (globalSectionsOverField k s A) at rank
  have three : 3 ≤ Module.finrank k (globalSectionsOverField k f G) := by omega
  by_contra! fixed
  have incl : (B.support : Set X) ⊆ Set.range i := by
    rw [show Set.range i = (D.support : Set X) from D.range_subschemeι]
    intro x hx
    by_contra off
    apply fixed (t.eval (op ⊤)) x hx
    exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme _ _ x).mpr off
  obtain ⟨E,intE,dimE,suppE⟩ := curveInsideClosed i B intB dimB incl
  have cuts (z : G.sections) (hz : IsRegularSection _ _ z) :
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      ∀ dc : topologicalKrullDim C.subscheme = 1, ConnectedSpace C.subscheme ∧
        intersectionNumber k f C.subschemeι 1 dc.le (fun _ => G) = 2 := by
    intro C dc
    let j := C.subschemeι
    let q := j ≫ f
    let L := (Scheme.Modules.pullback j).obj G
    letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ f))
    letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj j G
    have one := (anticanonicalSectionCurveRanks s dim A (Iso.refl A) ample t reg z hz).1
    change Module.finrank k (cohomologyOverField k q (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 at one
    letI := isIso_globalSections_of_finrank_cohomologyOverField_unit_zero_eq_one q one
    obtain ⟨genusEq,deg,_,_⟩ := anticanonicalSectionCurveNumerics s dim A (Iso.refl A) ample t reg z hz dc
    change genus q + 2 = Module.finrank k (globalSectionsOverField k s A) at genusEq
    change invertibleCurveDegree k q dc.le L = 2*(genus q : ℤ)-2 at deg
    have genusTwo : genus q = 2 := by omega
    refine ⟨connectedSpace_of_isIso_globalSections k q,(intersectionNumber_one_eq_invertibleCurveDegree k f j dc.le G).trans ?_⟩
    change invertibleCurveDegree k q dc.le L = 2
    rw [deg,genusTwo]; norm_num
  obtain ⟨v,x,xB,nonvan⟩ := degreeTwoSurface_noFixedCurve f dimD G
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i A ample) three cuts E intE dimE
  obtain ⟨w,eq⟩ := lift v
  have inPreimage : x ∈ (i ⁻¹' (B.support : Set X)) :=
    (congrArg (fun V : Set D.subscheme => x ∈ V) suppE).mp xB
  have xB' : i x ∈ B.support := inPreimage
  apply fixed w (i x) xB'
  rw [← eq, Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections] at nonvan
  exact nonvan

end FanoThreefolds.PanelE

end
