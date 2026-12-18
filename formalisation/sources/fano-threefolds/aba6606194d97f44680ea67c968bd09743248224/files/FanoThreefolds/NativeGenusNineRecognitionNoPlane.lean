import FanoThreefolds.NativeGenusNineRecognitionCutDegree
import FanoThreefolds.NativeGenusBoundPrimitiveSurface
import FanoThreefolds.NativeGenusBoundSurfaceImage
import FanoThreefolds.NativeGenusBoundPointJets
import FanoThreefolds.LowGenusImagePrimes

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Slice
open GenusBound GenusBound.Point GenusBound.Flag LowGenus
open PanelG.RegularCut

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance noPlaneTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z S : Scheme.{u}} {N : ℕ}

private theorem dimension_of_range (j : X ⟶ Z) [IsProper j] :
    topologicalKrullDim (Set.range j) = topologicalKrullDim j.image := by
  have h : (j.ker.support : Set Z) = Set.range j := by
    rw [j.support_ker,j.isClosedMap.isClosed_range.closure_eq]
  rw [← h]
  exact topologicalKrullDim_support_eq j.ker

set_option maxHeartbeats 500000 in
/-- Lift the generic point of a surface in the image. The closure of the lift
is a surface even if the map has positive-dimensional exceptional fibres. -/
theorem surface_preimage [IsIntegral X] [IsIntegral S]
    (t : Z ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (j : X ⟶ Z) [IsProper j] (dx : topologicalKrullDim X = 3)
    (dy : topologicalKrullDim j.image = 3)
    (i : S ⟶ Z) [IsClosedImmersion i] (ds : topologicalKrullDim S = 2)
    (inc : j.ker ≤ i.ker) :
    ∃ B : X.IdealSheafData, IsIntegral B.subscheme ∧ topologicalKrullDim B.subscheme = 2 ∧
      Set.range (B.subschemeι ≫ j) ⊆ Set.range i := by
  have hit : i (genericPoint S) ∈ (j.ker.support : Set Z) :=
    (Scheme.IdealSheafData.support_antitone inc) (i.range_subset_ker_support
      (Set.mem_range_self (genericPoint S)))
  rw [j.support_ker,j.isClosedMap.isClosed_range.closure_eq] at hit
  obtain ⟨x,hx⟩ := hit
  let W : Set X := closure {x}
  have irr : IsIrreducible W := isIrreducible_singleton.closure
  have cl : IsClosed W := isClosed_closure
  let B := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨W,cl⟩
  letI : IsReduced B.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  letI : IrreducibleSpace B.subscheme := Subtype.irreducibleSpace irr
  letI : IsIntegral B.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have sub : W ⊆ j ⁻¹' Set.range i := by
    apply closure_minimal _ (i.isClosedEmbedding.isClosed_range.preimage j.continuous)
    exact Set.singleton_subset_iff.mpr ⟨genericPoint S,hx.symm⟩
  have two : topologicalKrullDim (Set.range i) = 2 :=
    (IsHomeomorph.topologicalKrullDim_eq _ i.isEmbedding.toHomeomorph.isHomeomorph).symm.trans ds
  have proper : W ⊂ Set.univ := by
    refine ⟨Set.subset_univ W,?_⟩
    intro all
    have sur : Set.range j ⊆ Set.range i := by
      rintro _ ⟨a,rfl⟩
      exact sub (all (Set.mem_univ a))
    have h := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_le_of_subset sur
    rw [dimension_of_range j,dy,two] at h
    exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 2) h
  have ub : topologicalKrullDim W ≤ 2 :=
    topologicalKrullDim_le_pred_of_ssubset (n := 3) cl (IrreducibleSpace.isIrreducible_univ X)
      proper (by rw [topologicalKrullDim_univ,dx]; exact le_rfl)
  let g := B.subschemeι ≫ j
  have inside : Set.range i ⊆ Set.range g := by
    rintro _ ⟨a,rfl⟩
    have live : i (genericPoint S) ∈ Set.range g :=
      ⟨⟨x,subset_closure (Set.mem_singleton x)⟩,hx⟩
    exact ((genericPoint_specializes a).map i.continuous).mem_closed
      g.isClosedMap.isClosed_range live
  have low := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_le_of_subset inside
  rw [two,dimension_of_range g] at low
  refine ⟨B,inferInstance,le_antisymm ub (low.trans (MMP.Mori.topologicalKrullDim_image_le t g)),?_⟩
  rintro _ ⟨a,rfl⟩
  exact sub a.2

variable {V : Type v} [AddCommGroup V] [Module k V]

set_option maxHeartbeats 550000 in
private theorem exceptional_kernel (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (M : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    (cost : sections q (pointLineClass M - picardClass D) ≤ 1)
    (R : V →ₗ[k] globalSectionsOverField k q M) (inj : Function.Injective R)
    (all : ∀ a, (D.support : Set X) ⊆ (zeroScheme X M (R a)).support) :
    Module.finrank k V ≤ 1 := by
  let L := picardRep (pointLineClass M - picardClass D)
  letI il : Stacks.Ample.IsInvertibleModule X L := isInvertible_picardRep _
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : FiniteDimensional k (globalSectionsOverField k q M) := recognitionSectionsFinite q M
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q L
  letI : FiniteDimensional k (globalSectionsOverField k q L) := recognitionSectionsFinite q L
  have cl : pointLineClass L = pointLineClass M - picardClass D := picardClass_picardRep _
  have eq : pointLineClass L + picardClass D = pointLineClass M := by
    rw [cl,sub_add_cancel]
  obtain ⟨e⟩ := (X.picardClass_eq_iff _ _ _ _).mp
    ((Stacks.SheafOfModules.picardClass_schemeTensor X L (divisorSheaf D) il
      (Stacks.Divisors.isInvertible_invertibleSheaf_picard D)).trans eq)
  let f := (globalSectionsOverFieldMap k q (fixedResidualMultiply L D ≫ e.hom)).hom
  have inc : LinearMap.range R ≤ LinearMap.range f := by
    rintro _ ⟨a,rfl⟩
    have le : zeroScheme X M (R a) ≤ D := by
      refine (le_ker_of_range D.subschemeι _ ?_).trans_eq D.ker_subschemeι
      rw [D.range_subschemeι]
      exact all a
    exact (divide_cartier L M D e).2 _ le
  have left : sections q (pointLineClass M - picardClass D) =
      (Module.finrank k (globalSectionsOverField k q L) : ℤ) :=
    (congrArg (sections q) cl.symm).trans (sections_global q L il)
  have bound := (Submodule.finrank_mono inc).trans f.finrank_range_le
  rw [LinearMap.finrank_range_of_inj inj] at bound
  omega

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 620000 in
/-- Independent members of the tangent system have no common prime surface
on the blowup. Only the exceptional surface needs a separate estimate. -/
theorem no_fixed_surface
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 16)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    [IsIntegral (exceptionalIdeal I).subscheme]
    (de : topologicalKrullDim (exceptionalIdeal I).subscheme = 2)
    (M : (blowUp I).Modules) [im : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal I)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase I)).obj (sheafDual (canonicalBundle s)))
    (cost : sections (blowUpToBase I ≫ s) (pointLineClass M - picardClass (exceptionalIdeal I)) ≤ 1)
    (B : (blowUp I).IdealSheafData) [IsIntegral B.subscheme]
    (db : topologicalKrullDim B.subscheme = 2)
    (R : V →ₗ[k] globalSectionsOverField k (blowUpToBase I ≫ s) M)
    (inj : Function.Injective R) (rank : 2 ≤ Module.finrank k V) :
    ¬ ∀ a, (B.support : Set (blowUp I)) ⊆ (zeroScheme (blowUp I) M (R a)).support := by
  intro fixed
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp I) := isIntegral_blowUp I nz
  let f := blowUpToBase I
  let E := exceptionalIdeal I
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal I nz
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase I))
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  by_cases sub : (B.support : Set (blowUp I)) ⊆ E.support
  · have eq := surface_support_eq B E db de.le sub
    have small := exceptional_kernel (f ≫ s) E M cost R inj (fun a => eq.ge.trans (fixed a))
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (rank.trans small)
  have out : ¬ Set.range B.subschemeι ⊆ (E.support : Set (blowUp I)) := by
    rw [B.range_subschemeι]
    exact sub
  have image := image_off_exceptional s I B.subschemeι db out
  obtain ⟨L,lin,compare⟩ := lift_system s f H M (E^2) e (f ≫ s) rfl R inj
  refine primitive_surface s dim v L lin rank (B.subschemeι ≫ f).ker image ?_
  intro a
  rw [Scheme.Hom.support_ker]
  refine closure_minimal ?_ (zeroScheme Y H (L a)).support.isClosed
  rintro _ ⟨z,rfl⟩
  by_contra outside
  have live := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (L a) (f (B.subschemeι z))).2 outside
  have hit := ((compare a (B.subschemeι z)).mp live).2
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M (R a) _).mp hit (fixed a z.2)

set_option maxHeartbeats 500000 in
theorem lift_vanishing_forms (q : X ⟶ Spec (.of k))
    (M : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    (j : X ⟶ Space k N) (face : j ≫ projToSpecCoeff k N = q) (e : cutTwist j 1 ≅ M)
    (nd : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k N) 1)))
    (R : V →ₗ[k] polyGrading k N 1) (inj : Function.Injective R)
    (B : X.IdealSheafData) (hit : ∀ a, ∀ x : B.subscheme,
      (R a).val ∈ (j (B.subschemeι x)).asHomogeneousIdeal) :
    ∃ T : V →ₗ[k] globalSectionsOverField k q M, Function.Injective T ∧
      ∀ a, (B.support : Set X) ⊆ (zeroScheme X M (T a)).support := by
  subst q
  let q := j ≫ projToSpecCoeff k N
  let f := (globalSectionsOverFieldMap k q e.hom).hom
  have inF : Function.Injective f := fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h
  let T := f.comp ((restrictForms j 1).comp R)
  refine ⟨T,inF.comp ((restrictLinear_injective j nd).comp inj),?_⟩
  intro a x hx
  let z := restrictForms j 1 (R a)
  have eq : zeroScheme X (cutTwist j 1) z = zeroScheme X M (T a) :=
    zeroScheme_eq_of_iso e (rfl : e.hom.app ⊤ z = T a)
  rw [← eq]
  by_contra h
  have w := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme (cutTwist j 1) z x).2 h
  exact (nonvanishing_restrictForms_iff j 1 (R a) x).mp w (hit a ⟨x,hx⟩)

set_option maxHeartbeats 730000 in
/-- A surface in the tangent image cannot lie in two independent linear
hyperplanes. In particular the projected threefold contains no plane. -/
theorem tangent_no_surface
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 16)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    [IsIntegral (exceptionalIdeal I).subscheme]
    (de : topologicalKrullDim (exceptionalIdeal I).subscheme = 2)
    (dx : topologicalKrullDim (blowUp I) = 3)
    (M : (blowUp I).Modules) [im : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal I)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase I)).obj (sheafDual (canonicalBundle s)))
    (cost : sections (blowUpToBase I ≫ s) (pointLineClass M - picardClass (exceptionalIdeal I)) ≤ 1)
    (j : blowUp I ⟶ Space k 6) [IsProper j] (tri : j ≫ projToSpecCoeff k 6 = blowUpToBase I ≫ s)
    (pol : cutTwist j 1 ≅ M)
    (nd : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1)))
    (dy : topologicalKrullDim j.image = 3)
    (i : S ⟶ Space k 6) [IsClosedImmersion i] [IsIntegral S]
    (ds : topologicalKrullDim S = 2)
    (R : V →ₗ[k] polyGrading k 6 1) (inj : Function.Injective R)
    (rank : 2 ≤ Module.finrank k V) (van : ∀ a, equationIdeal (R a) ≤ i.ker) :
    ¬ j.ker ≤ i.ker := by
  intro inc
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsIntegral (blowUp I) := isIntegral_blowUp I nz
  obtain ⟨B,intB,db,sub⟩ := surface_preimage (projToSpecCoeff k 6) j dx dy i ds inc
  letI := intB
  have hit (a : V) (x : B.subscheme) :
      (R a).val ∈ (j (B.subschemeι x)).asHomogeneousIdeal := by
    obtain ⟨y,hy⟩ := sub (Set.mem_range_self x)
    change i y = j (B.subschemeι x) at hy
    rw [← hy]
    exact mem_imagePrime_of_equation i 1 (R a) (van a) y
  obtain ⟨T,it,t⟩ := lift_vanishing_forms _ M j tri pol nd R inj B hit
  exact no_fixed_surface s dim v I nz de M e cost B db T it rank t

end FanoThreefolds.PanelE.GenusNineRecognition.Slice
