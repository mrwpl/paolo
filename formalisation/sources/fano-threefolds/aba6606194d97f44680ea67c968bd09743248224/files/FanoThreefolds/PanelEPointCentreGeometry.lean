import FanoThreefolds.PanelEResidualDoubledNonPair
import FanoThreefolds.PanelEFiniteAnticanonicalMap
import MMP.AlgebraicGeometry.Singularities.Basic
import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Properties.AmpleExternalTensorProduct
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import FanoThreefolds.PanelEPointSteinCurve
import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Regular
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import FanoThreefolds.PanelEPointFiniteBase
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullbackCycles.SchemeTheoreticImage
import StacksFrontier.AlgebraicGeometry.IrreducibleComponentSubscheme.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegree

section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open Stacks.ProjectiveFromSections

universe u
namespace FanoThreefolds.PanelE

/-- For the original complete anticanonical system, generation is equivalent to
some original section having nonzero first jet at each closed point. -/
theorem anticanonicalGeneration_iff_closed_firstJet
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI inv := PanelG.threefoldAnticanonicalInvertible s dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ D : X.picardGroup, X.picardClass A cls = r • D} 1 →
    (GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) ↔
      ∀ x : X, IsClosed ({x} : Set X) → ∃ t : Γ(A,⊤),
        ¬ AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A t) x ≤ maximalIdeal (X.presheaf.stalk x)^2) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho idx => ⟨?_, ?_⟩
  · intro generated x _
    obtain ⟨t, unit⟩ := exists_mem_nvCover_of_generatesStalks (id : Γ(A,⊤) → Γ(A,⊤)) generated x
    refine ⟨t, ?_⟩
    have misses := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme A t x).1 unit
    have top := (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support
      (zeroScheme X A t) x).2 (fun h => misses (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.2 h))
    intro double
    rw [top] at double
    exact (maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top
      (top_le_iff.mp (double.trans (Ideal.pow_le_self two_ne_zero)))
  · intro jets
    by_contra fails
    obtain ⟨x, closed, _, _, double⟩ :=
      anticanonicalFailure_hasClosedDoubledNonTwoGeneratedStalk s dim ample rho idx fails
    obtain ⟨t, first⟩ := jets x closed
    exact first ((completeBase_stalk_le_iff_sections A x _).1 double t)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace MMP.Mori

universe u
namespace FanoThreefolds.PanelE

/-- A divisor with a prescribed discrepancy property above a Noetherian space
contains a centre which is minimal among all centres with that property. -/
theorem exists_minimal_divisorCentre_under {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [NoetherianSpace X]
    (s : X ⟶ Spec (.of k)) (P : DivisorOver k s → Prop) (v : DivisorOver k s) (hv : P v) :
    ∃ w : DivisorOver k s, P w ∧ (w.center : Set X) ⊆ v.center ∧
      ∀ z : DivisorOver k s, P z → (z.center : Set X) ⊆ w.center → z.center = w.center := by
  classical
  let C (e : DivisorOver k s) : Closeds X := ⟨e.center, e.center.isClosed⟩
  let T : Set (Closeds X) := {Z | Z ≤ C v ∧ ∃ e, P e ∧ C e = Z}
  have live : T.Nonempty := ⟨C v, le_rfl, v, hv, rfl⟩
  obtain ⟨Z, ⟨under, w, hw, eq⟩, minimal⟩ := wellFounded_lt.has_min T live
  subst Z
  refine ⟨w, hw, under, ?_⟩
  intro z hz sub
  have le : C z ≤ C w := sub
  have mem : C z ∈ T := ⟨le.trans under, z, hz, rfl⟩
  have same : C z = C w := le.eq_of_not_lt (minimal (C z) mem)
  exact SetLike.ext' (congrArg (fun F : Closeds X => (F : Set X)) same)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelE

/-- A closed subscheme of a product whose first projection factors through a
separated scheme embeds in the resulting product, with both prescribed projections. -/
theorem closedImmersion_factored_product {X P B Q S : Scheme.{u}}
    (s : X ⟶ S) (p : P ⟶ S) (b : B ⟶ X) [IsSeparated (b ≫ s)]
    (i : Q ⟶ pullback s p) [IsClosedImmersion i] (h : Q ⟶ B)
    (overX : h ≫ b = i ≫ pullback.fst s p) :
    ∃ j : Q ⟶ pullback (b ≫ s) p, IsClosedImmersion j ∧
      j ≫ pullback.fst _ _ = h ∧ j ≫ pullback.snd _ _ = i ≫ pullback.snd s p := by
  have triangle : h ≫ (b ≫ s) = (i ≫ pullback.snd s p) ≫ p := by
    rw [← Category.assoc, overX, Category.assoc, pullback.condition, Category.assoc]
  let j := pullback.lift h (i ≫ pullback.snd s p) triangle
  let m : pullback (b ≫ s) p ⟶ pullback s p :=
    pullback.lift (pullback.fst (b ≫ s) p ≫ b) (pullback.snd (b ≫ s) p)
      (by rw [Category.assoc]; exact pullback.condition)
  have snd : m ≫ pullback.snd s p = pullback.snd (b ≫ s) p := pullback.lift_snd ..
  letI : IsSeparated (m ≫ pullback.snd s p) := by rw [snd]; infer_instance
  letI : IsSeparated m := IsSeparated.of_comp m (pullback.snd s p)
  have original : j ≫ m = i := by
    apply pullback.hom_ext
    · simp [j, m, Category.assoc, overX]
    · simp [j, m, Category.assoc]
  letI : IsClosedImmersion (j ≫ m) := by rw [original]; infer_instance
  exact ⟨j, IsClosedImmersion.of_comp j m, pullback.lift_fst .., pullback.lift_snd ..⟩

/-- External ample sheaves remain ample on this closed-centre factorisation. -/
theorem ampleOn_factored_product {X P B Q : Scheme.{u}} {k : Type u} [Field k]
    (s : X ⟶ Spec (.of k)) (p : P ⟶ Spec (.of k)) (b : B ⟶ X) [IsSeparated (b ≫ s)]
    (i : Q ⟶ pullback s p) [IsClosedImmersion i] (h : Q ⟶ B)
    (overX : h ≫ b = i ≫ pullback.fst s p) (L : B.Modules) (N : P.Modules)
    [Stacks.Ample.IsInvertibleModule B L] [Stacks.Ample.IsInvertibleModule P N]
    (ampL : Stacks.Ample.IsAmple B L) (ampN : Stacks.Ample.IsAmple P N) :
    ∃ j : Q ⟶ pullback (b ≫ s) p, IsClosedImmersion j ∧
      j ≫ pullback.fst _ _ = h ∧ j ≫ pullback.snd _ _ = i ≫ pullback.snd s p ∧
      let T := Stacks.AmpleExternalTensor.externalTensor (b ≫ s) p L N
      letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback j.toLRSHom.toShHom T
      Scheme.Modules.IsAmple Q ((Scheme.Modules.pullback j).obj T) := by
  obtain ⟨j, closed, first, second⟩ := closedImmersion_factored_product s p b i h overX
  letI := closed
  refine ⟨j, closed, first, second, ?_⟩
  let T := Stacks.AmpleExternalTensor.externalTensor (b ≫ s) p L N
  letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback j.toLRSHom.toShHom T
  exact Scheme.Modules.isAmple_pullback_of_isClosedImmersion j T
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ T).2
      (Stacks.AmpleExternalTensor.isAmple_externalTensor_of_isAffine (b ≫ s) p L N ampL ampN))

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
namespace FanoThreefolds.PanelE

/-- A normal proper source projecting dominantly onto an integral curve has an
actual normal Stein curve. If the pulled-back polarization has no sections,
the dualizing bundle of that curve has nonzero first cohomology even upstairs. -/
theorem exists_dualizingObstruction_on_steinCurve
    {k : Type u} [Field k] [IsAlgClosed k] {B Q : Scheme.{u}}
    (p : B ⟶ Spec (.of k)) [IsProper p] (d : topologicalKrullDim B = 1)
    (f : Q ⟶ B) [IsProper f] [IsDominant f] [IsNormal Q] [IsVariety k (f ≫ p)]
    (L : B.Modules) [Stacks.Ample.IsInvertibleModule B L] (amp : Scheme.Modules.IsAmple B L)
    (zero : Subsingleton Γ((Scheme.Modules.pullback f).obj L, ⊤)) :
    ∃ (C : Scheme.{u}) (h : Q ⟶ C) (b : C ⟶ B) (fact : h ≫ b = f)
      (_ : IsFinite b) (_ : IsIntegral C) (_ : IsNormal C) (_ : IsGorenstein C)
      (_ : IsProper (b ≫ p)) (dc : topologicalKrullDim C = 1),
      let W := Stacks.Duality.dualizingSheafOverField (b ≫ p)
      let M := (Scheme.Modules.pullback b).obj L
      letI := isInvertible_dualizingSheafOverField_of_connectedSpace k (b ≫ p) dc
      letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback b.toLRSHom.toShHom L
      IsIso h.c ∧ Scheme.Modules.IsAmple C M ∧
      2 * invertibleCurveDegree k (b ≫ p) dc.le M ≤ invertibleCurveDegree k (b ≫ p) dc.le W ∧
      ¬ IsZero (Hgroup Q.ringCatSheaf ⊤ 1 ((Scheme.Modules.pullback h).obj W)) := by
  obtain ⟨C,h,b,⟨stein⟩,_,_,_,_,finite,varC,_,normal,_⟩ :=
    MMP.Resolution.Bridges.exists_steinFactorization_of_isVariety (f ≫ p) p f rfl
  letI : IsFinite b := finite
  letI : IsIntegral C := varC.toIsIntegral
  letI : IsNormal C := normal inferInstance
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (b ≫ p)
  letI : IsDominant (h ≫ b) := stein.comp ▸ (inferInstance : IsDominant f)
  letI : IsDominant b := IsDominant.of_comp h b
  have dc : topologicalKrullDim C = 1 := (topologicalKrullDim_eq_of_isFinite_of_isDominant b).trans d
  letI : IsGorenstein C := isGorenstein_of_isRegular C (isRegular_of_isNormal_of_topologicalKrullDim_le_one C dc.le)
  letI : IsIso h.c := stein.structureSheaf
  let M := (Scheme.Modules.pullback b).obj L
  letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback b.toLRSHom.toShHom L
  let e : (Scheme.Modules.pullback h).obj M ≅ (Scheme.Modules.pullback f).obj L :=
    (Scheme.Modules.pullbackComp h b).app L ≪≫ (Scheme.Modules.pullbackCongr stein.comp).app L
  have z : Subsingleton Γ((Scheme.Modules.pullback h).obj M, ⊤) :=
    ⟨fun x y => (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1 (zero.elim _ _)⟩
  obtain ⟨deg, nz⟩ := steinCurve_dualizing_obstruction (b ≫ p) dc h M z
  exact ⟨C,h,b,stein.comp,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    dc,stein.structureSheaf,isAmple_pullback_of_isFinite b L amp,deg,nz⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] recognitionDivisorInvertible

/-- If the pullback of a line has zero global sections on an integral source,
its scheme-theoretic image inside a base of dimension at most one is an
integral curve. The image need not be smooth or normal. -/
theorem sectionless_projection_image_curve {X Q : Scheme.{u}} [IsIntegral Q]
    (r : Q ⟶ X) [QuasiCompact r] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (I : X.IdealSheafData) (small : topologicalKrullDim I.subscheme ≤ 1)
    (inside : Set.range r ⊆ (I.support : Set X))
    (zero : Subsingleton Γ((Scheme.Modules.pullback r).obj A, ⊤)) :
    IsIntegral r.image ∧ topologicalKrullDim r.image = 1 := by
  classical
  letI : IsIntegral r.image := Stacks.Chow.isIntegral_image r
  refine ⟨inferInstance, le_antisymm ?_ ?_⟩
  · have imageRange : Set.range r.imageι = closure (Set.range r) :=
      r.ker.range_subschemeι.trans r.support_ker
    have contained : Set.range r.imageι ⊆ (I.support : Set X) := by
      rw [imageRange]
      exact closure_minimal inside I.support.isClosed
    have bound := topologicalKrullDim_le_of_subset contained
    rw [topologicalKrullDim_range_eq r.imageι, ← I.range_subschemeι,
      topologicalKrullDim_range_eq I.subschemeι] at bound
    exact bound.trans small
  · by_contra! h
    letI : Subsingleton r.image :=
      StacksTag09NX.subsingleton_of_topologicalKrullDim_le_zero _ (dim_le_zero_of_lt_one h)
    let j := r.imageι
    let f := r.toImage
    let M := (Scheme.Modules.pullback j).obj A
    letI := isInvertible_pullbackObj j A
    let q : Q := Classical.choice (inferInstance : Nonempty Q)
    obtain ⟨e⟩ := MMP.Mori.nonempty_iso_unit_of_subsingleton M (f q)
    let trivial : (Scheme.Modules.pullback r).obj A ≅ SheafOfModules.unit Q.ringCatSheaf :=
      (Scheme.Modules.pullbackCongr r.toImage_imageι.symm).app A ≪≫
      ((Scheme.Modules.pullbackComp f j).app A).symm ≪≫
      (Scheme.Modules.pullback f).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso f
    letI : Nonempty (⊤ : Q.Opens) := ⟨⟨q, by trivial⟩⟩
    letI : Nontrivial Γ(Q, ⊤) := Scheme.component_nontrivial Q ⊤
    have bad : Subsingleton Γ(Q, ⊤) :=
      (sectionsLinearEquivOfIso trivial ⊤).toEquiv.subsingleton_congr.mp zero
    obtain ⟨a,b,ne⟩ := exists_pair_ne (Γ(Q,⊤))
    exact ne (bad.elim a b)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] recognitionDivisorInvertible

/-- A proper normal integral centre inside a one-dimensional base with no
sections of the restricted ample line projects through an actual proper
Gorenstein curve over the original field. Its dualizing line detects a
nonzero cohomology group on the centre. -/
theorem sectionlessCentre_projects_through_SteinCurve
    {k : Type u} [Field k] [IsAlgClosed k] {X Q : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProper s] (r : Q ⟶ X) [vq : IsVariety k (r ≫ s)] [IsProper (r ≫ s)] [IsNormal Q]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (ample : Scheme.Modules.IsAmple X A)
    (I : X.IdealSheafData) (small : topologicalKrullDim I.subscheme ≤ 1)
    (inside : Set.range r ⊆ (I.support : Set X))
    (zero : Subsingleton Γ((Scheme.Modules.pullback r).obj A, ⊤)) :
    ∃ (C : Scheme.{u}) (h : Q ⟶ C) (b : C ⟶ X), h ≫ b = r ∧
      ∃ (_ : IsIntegral C) (_ : IsGorenstein C) (_ : IsProper (b ≫ s))
        (dc : topologicalKrullDim C = 1),
      let M := (Scheme.Modules.pullback b).obj A
      letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback b.toLRSHom.toShHom A
      IsIso h.c ∧ Scheme.Modules.IsAmple C M ∧
      Subsingleton Γ((Scheme.Modules.pullback h).obj M, ⊤) ∧
      ¬ IsZero (Hgroup Q.ringCatSheaf ⊤ 1 ((Scheme.Modules.pullback h).obj
        (Stacks.Duality.dualizingSheafOverField (b ≫ s)))) := by
  classical
  letI : IsIntegral Q := vq.toIsIntegral
  letI : IsProper r := IsProper.of_comp r s
  let j := r.imageι
  let f := r.toImage
  let p := j ≫ s
  let L := (Scheme.Modules.pullback j).obj A
  letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback j.toLRSHom.toShHom A
  letI : IsProper j := inferInstanceAs (IsProper r.ker.subschemeι)
  letI : IsProper p := inferInstanceAs (IsProper (j ≫ s))
  letI : IsProper f := Stacks.Chow.isProper_toImage r
  letI : IsDominant f := inferInstanceAs (IsDominant r.toImage)
  have rf : f ≫ j = r := r.toImage_imageι
  have fs : f ≫ p = r ≫ s := (Category.assoc f j s).symm.trans (congrArg (· ≫ s) rf)
  letI : IsVariety k (f ≫ p) := fs.symm ▸ vq
  obtain ⟨_, dim⟩ := sectionless_projection_image_curve r A I small inside zero
  have ez : (Scheme.Modules.pullback f).obj L ≅ (Scheme.Modules.pullback r).obj A :=
    (Scheme.Modules.pullbackComp f j).app A ≪≫ (Scheme.Modules.pullbackCongr rf).app A
  have z : Subsingleton Γ((Scheme.Modules.pullback f).obj L,⊤) :=
    (sectionsLinearEquivOfIso ez ⊤).toEquiv.subsingleton_congr.mpr zero
  obtain ⟨C,h,b,fac,fin,intC,normal,gor,proper,dc,stein,amp,_,nonzero⟩ :=
    exists_dualizingObstruction_on_steinCurve p dim f L (isAmple_pullback_of_isFinite j A ample) z
  letI : IsIntegral C := intC
  letI : IsGorenstein C := gor
  let a := b ≫ j
  have factorization : h ≫ a = r := (Category.assoc h b j).symm.trans ((congrArg (· ≫ j) fac).trans rf)
  have toBase : a ≫ s = b ≫ p := Category.assoc b j s
  letI : IsProper (a ≫ s) := toBase.symm ▸ proper
  letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback a.toLRSHom.toShHom A
  have ab : (Scheme.Modules.pullback b).obj L ≅ (Scheme.Modules.pullback a).obj A :=
    (Scheme.Modules.pullbackComp b j).app A
  let eh : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback a).obj A) ≅
      (Scheme.Modules.pullback r).obj A :=
    (Scheme.Modules.pullbackComp h a).app A ≪≫ (Scheme.Modules.pullbackCongr factorization).app A
  refine ⟨C,h,a,factorization,intC,gor,inferInstance,dc,stein,Scheme.Modules.isAmple_of_iso ab amp,
    (sectionsLinearEquivOfIso eh ⊤).toEquiv.subsingleton_congr.mpr zero, ?_⟩
  simpa only [a, p, Category.assoc] using nonzero

end FanoThreefolds.PanelE

end

