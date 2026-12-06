import FanoThreefolds.PanelEPointFiniteBase
import FanoThreefolds.PanelEPointResiduals
import FanoThreefolds.PanelEAssembly
import StacksFrontier.Topology.Irreducible.DisjointComponentLocus
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.Topology
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Topology.Irreducible

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

private theorem curve_component_in_base {X : Scheme.{u}} (I B : X.IdealSheafData)
    (small : topologicalKrullDim I.subscheme ≤ 1) [IsIntegral B.subscheme]
    (curve : topologicalKrullDim B.subscheme = 1) (subset : (B.support : Set X) ⊆ I.support) :
    (I.subschemeι ⁻¹' (B.support : Set X)) ∈ irreducibleComponents I.subscheme := by
  let T := I.subschemeι ⁻¹' (B.support : Set X)
  let e : B.subscheme ≃ₜ T := {
    toFun := fun b => ⟨⟨b.1,subset b.2⟩,b.2⟩
    invFun := fun z => ⟨z.1.1,z.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (B.subschemeι.continuous.subtype_mk _).subtype_mk _
    continuous_invFun := (I.subschemeι.continuous.comp continuous_subtype_val).subtype_mk _ }
  letI : IrreducibleSpace T := e.irreducibleSpace_iff.mp inferInstance
  have closed : IsClosed T := B.support.isClosed.preimage I.subschemeι.continuous
  have irr : IsIrreducible T := isIrreducible_iff_irreducibleSpace.mpr inferInstance
  let D : IrreducibleCloseds I.subscheme := ⟨T,irr,closed⟩
  have one : topologicalKrullDim (D : Set I.subscheme) = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq e.symm e.symm.isHomeomorph).trans curve
  rw [irreducibleComponents_eq_maximals_closed]
  refine ⟨⟨closed,irr⟩,?_⟩
  intro S hS inc
  let E : IrreducibleCloseds I.subscheme := ⟨S,hS.2,hS.1⟩
  by_contra out
  have strict : D < E := lt_of_le_not_ge inc out
  have less := topologicalKrullDim_coe_lt_coe_of_lt D E strict (by rw [one]; decide)
  rw [one] at less
  exact (not_lt_of_ge ((topologicalKrullDim_subspace_le I.subscheme S).trans small)) less

/-- On an integral one-dimensional component of a closed base of dimension at most
one, choose a smooth closed point through which no different integral base curve passes. -/
theorem unique_fixedCurve_at_smoothPoint_mem {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsNoetherian X]
    (I B : X.IdealSheafData) (small : topologicalKrullDim I.subscheme ≤ 1)
    [IsIntegral B.subscheme] (dB : topologicalKrullDim B.subscheme = 1)
    (within : (B.support : Set X) ⊆ I.support) (V : B.subscheme.Opens)
    (nonemptyV : (V : Set B.subscheme).Nonempty) :
    ∃ b : B.subscheme, b ∈ V ∧ IsClosed ({b} : Set B.subscheme) ∧
      InfinitesimalLifting.SmoothAt (B.subschemeι ≫ s) b ∧
      ∀ J : X.IdealSheafData, IsIntegral J.subscheme → topologicalKrullDim J.subscheme = 1 →
        (J.support : Set X) ⊆ I.support → B.subschemeι b ∈ J.support → J = B := by
  classical
  letI : NoetherianSpace X := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := X)
  letI : NoetherianSpace I.subscheme := I.subschemeι.isClosedEmbedding.isInducing.noetherianSpace
  let G := irreducibleComponents I.subscheme
  let F (g : G) : Set I.subscheme := g.1
  letI : Finite G := (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme)).to_subtype
  choose η generic using fun g : G =>
    QuasiSober.sober g.2.1 (isClosed_of_mem_irreducibleComponents _ g.2)
  let g : G := ⟨_,curve_component_in_base I B small dB within⟩
  let j (b : B.subscheme) : I.subscheme := ⟨b.1,within b.2⟩
  have cj : Continuous j := B.subschemeι.continuous.subtype_mk _
  let U := j ⁻¹' disjointLocus F
  have opened : IsOpen U := (isOpen_disjointLocus (fun i : G =>
    isClosed_of_mem_irreducibleComponents _ i.2)).preimage cj
  let bg : B.subscheme := ⟨(η g).1,(generic g).mem⟩
  have hg : (η g) ∈ disjointLocus F :=
    genericPoint_mem_disjointLocus (fun i : G => i.2) Subtype.val_injective generic g
  have denseU : Dense U := (preirreducibleSpace_iff_open_dense B.subscheme).mp inferInstance
    opened ⟨bg,show j bg ∈ disjointLocus F from hg⟩
  obtain ⟨b,⟨inV,good⟩,smooth,closed⟩ := exists_closedPoint_smoothAt_mem k (B.subschemeι ≫ s)
    (V.isOpen.inter opened) (denseU.inter_open_nonempty _ V.isOpen nonemptyV)
  refine ⟨b,inV,closed,smooth,?_⟩
  intro J hJ dJ withinJ passes
  letI : IsIntegral J.subscheme := hJ
  let t : G := ⟨_,curve_component_in_base I J small dJ withinJ⟩
  have same : g = t := by
    by_contra ne
    exact good g t ne ⟨b.2,passes⟩
  have sends : F g = F t := congrArg F same
  have supEq : J.support = B.support := by
    ext x
    constructor
    · intro hx
      let z : I.subscheme := ⟨x,withinJ hx⟩
      exact (congrArg (fun T : Set I.subscheme => z ∈ T) sends).mpr hx
    · intro hx
      let z : I.subscheme := ⟨x,within hx⟩
      exact (congrArg (fun T : Set I.subscheme => z ∈ T) sends).mp hx
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme J B.support supEq).trans
    (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme B B.support rfl).symm

/-- If all original anticanonical sections vanish to second order along an integral
fixed curve, the anticanonical line has degree exactly one on that curve. The
calculation uses an ordinary smooth point lying on only the chosen component. -/
theorem anticanonicalDegree_of_doubledFixedCurve
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (B : X.IdealSheafData) [IsIntegral B.subscheme]
    (dB : topologicalKrullDim B.subscheme = 1) :
    let H := sheafDual (canonicalBundle s)
    letI inv := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 inv
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ c : X.picardGroup, X.picardClass H cls = r • c} 1 →
    (∀ x ∈ B.support, ∀ t : Γ(H,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X H t) x ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)^2) →
    MMP.Mori.degreeOn k s B.subschemeι dB.le H = 1 := by
  let H := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho idx doubled => ?_
  letI : IsProper s := isProper_of_isProjectiveMorphism s v.isProjective
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (PanelG.threefoldAnticanonicalInvertible s dim)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := {}
  let I := fixedCompleteBaseIdeal H
  let U := ⨆ t : Γ(H,⊤), nonvanishingOpen X H t
  have small := anticanonicalBaseSubscheme_dimension_le_one s dim ample rho idx I.subscheme I.subschemeι
    ((fixedCompleteBaseIdeal_le_iff H I).mp le_rfl)
  have inI (x : X) : x ∈ I.support ↔ ∀ t : Γ(H,⊤), x ∈ (zeroScheme X H t).support := by
    simp only [I,fixedCompleteBaseIdeal,Scheme.IdealSheafData.support_iSup,Closeds.mem_iInf]
  have within : (B.support : Set X) ⊆ I.support := by
    intro x hx
    apply (inI x).mpr
    intro t
    by_contra misses
    have top := (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support _ x).mpr misses
    have m := (doubled x hx t).trans (Ideal.pow_le_self two_ne_zero)
    rw [top] at m
    exact (IsLocalRing.maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top (top_le_iff.mp m)
  obtain ⟨b,_,hb,sm,unique⟩ := unique_fixedCurve_at_smoothPoint_mem s I B small dB within
    ⊤ (show (Set.univ : Set B.subscheme).Nonempty from Set.univ_nonempty)
  let x := B.subschemeι b
  have cl : IsClosed ({x} : Set X) := by
    simpa only [Set.image_singleton] using B.subschemeι.isClosedEmbedding.isClosedMap _ hb
  have orders (t : Γ(H,⊤)) := (le_pointIdealSquare_iff_stalk (zeroScheme X H t) cl).mpr
    (doubled x b.2 t)
  let P := Scheme.IdealSheafData.vanishingIdeal (⟨{x},cl⟩ : Closeds X)
  let f := blowUpToBase P
  obtain ⟨C,i,hi,hc,hp,dc,integral,imageDim,fixed,⟨y,hy⟩,pos,bound⟩ :=
    anticanonicalDoublePoint_fixedCurveThrough s dim x cl ample rho idx orders
  letI : IsClosedImmersion i := hi
  letI : IsIntegral C := hc
  letI : IsProper (i ≫ f ≫ s) := hp
  let φ := i ≫ f
  letI : IsCurve k (i ≫ f ≫ s) := {toIsIntegral := hc, topologicalKrullDim_eq_one := dc}
  letI : IsProper (φ ≫ s) := by simpa only [φ, Category.assoc] using hp
  letI : IsCurve k (φ ≫ s) := {toIsIntegral := hc, topologicalKrullDim_eq_one := dc}
  letI : IsCurve k (B.subschemeι ≫ s) := {toIsIntegral := inferInstance, topologicalKrullDim_eq_one := dB}
  have inBase : (φ.ker.support : Set X) ⊆ I.support := by
    intro z hz
    apply (inI z).mpr
    intro t
    by_contra out
    exact fixed hz (Opens.mem_iSup.mpr ⟨t,(mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H t z).mpr out⟩)
  have kerEq := unique φ.ker integral imageDim inBase (φ.range_subset_ker_support ⟨y,hy⟩)
  have kerLe : B.subschemeι.ker ≤ φ.ker := B.ker_subschemeι.le.trans kerEq.symm.le
  let h := IsClosedImmersion.lift B.subschemeι φ kerLe
  have tri : h ≫ B.subschemeι = φ := IsClosedImmersion.lift_fac _ _ _
  have nc : ¬ ∃ a : B.subscheme, ∀ t : C, h t = a := by
    rintro ⟨a,eq⟩
    have singleton : Set.range φ = {B.subschemeι a} := by
      ext z
      constructor
      · rintro ⟨c,rfl⟩
        change φ c = B.subschemeι a
        rw [←tri,Scheme.Hom.comp_apply,eq]
      · rintro rfl
        refine ⟨y,?_⟩
        rw [←tri,Scheme.Hom.comp_apply,eq]
    have zero := MMP.Mori.degreeOn_eq_zero_of_range_eq_singleton s φ H ⟨_,singleton⟩
    exact (ne_of_gt pos) zero
  obtain ⟨n,hn,exc,all⟩ := pointBlowup_curve_degrees_at_smooth_image_point s B.subschemeι b hb sm
    x cl rfl i h tri nc
  have pull := (all H).1
  have same := MMP.Mori.degreeOn_pullback_eq_degreeOn_comp (f ≫ s) s f i rfl dc.le H
  rw [same] at pull
  change MMP.Mori.degreeOn k s φ dc.le H = n * MMP.Mori.degreeOn k s B.subschemeι dB.le H at pull
  rw [pull] at pos bound
  rw [exc,mul_comm (2 : ℤ) n] at bound
  have positive : 0 < MMP.Mori.degreeOn k s B.subschemeι dB.le H := pos_of_mul_pos_right pos hn.le
  have below : MMP.Mori.degreeOn k s B.subschemeι dB.le H < 2 := lt_of_mul_lt_mul_left bound hn.le
  have one (z : ℤ) (hz : 0 < z) (hz' : z < 2) : z = 1 := by omega
  exact one (MMP.Mori.degreeOn k s B.subschemeι dB.le H) positive below

end FanoThreefolds.PanelE
