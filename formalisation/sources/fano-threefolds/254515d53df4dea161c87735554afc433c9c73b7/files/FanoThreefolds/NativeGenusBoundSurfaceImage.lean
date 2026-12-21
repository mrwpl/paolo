import FanoThreefolds.NativeGenusBoundSurfaceContraction
import FanoThreefolds.NativeGenusBoundPrimitiveSurface
import FanoThreefolds.NativeGenusBoundTriplePoint
import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (picardClass)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y Z S T : Scheme.{u}}

private theorem surface_range_eq (i : S ⟶ Y) [IsClosedImmersion i] :
    topologicalKrullDim (Set.range i) = topologicalKrullDim S :=
  (IsHomeomorph.topologicalKrullDim_eq _ i.isEmbedding.toHomeomorph.isHomeomorph).symm

/-- The dimension of a scheme image is monotone in the set of points
in the range. -/
theorem scheme_image_dim_mono (i : S ⟶ Y) (j : T ⟶ Y) [QuasiCompact i] [QuasiCompact j]
    (inc : Set.range i ⊆ Set.range j) : topologicalKrullDim i.image ≤ topologicalKrullDim j.image := by
  have sub : Set.range i.imageι ⊆ Set.range j.imageι := by
    rw [range_imageι_eq_closure_range,range_imageι_eq_closure_range]
    exact closure_mono inc
  have h := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_le_of_subset sub
  rw [surface_range_eq i.imageι,surface_range_eq j.imageι] at h
  exact h

/-- Any integral surface meeting the open complement of the exceptional
divisor has two-dimensional scheme image under the blowdown. -/
theorem image_off_exceptional [IsLocallyNoetherian Y] [IsIntegral S]
    (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (I : Y.IdealSheafData) (i : S ⟶ blowUp I) [IsClosedImmersion i]
    (d : topologicalKrullDim S = 2)
    (out : ¬ Set.range i ⊆ ((exceptionalIdeal I).support : Set (blowUp I))) :
    topologicalKrullDim (i ≫ blowUpToBase I).image = 2 := by
  let f := blowUpToBase I
  let U : Y.Opens := ⟨I.supportᶜ,I.support.isClosed.isOpen_compl⟩
  let V := f ⁻¹ᵁ U
  let W := i ⁻¹ᵁ V
  letI : IsIso (f ∣_ U) := isIso_blowUp_restrict_compl_support I
  have ne : (W : Set S).Nonempty := by
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Set.not_subset.mp out
    refine ⟨x,?_⟩
    change i x ∉ (I.comap f).support at hx
    rw [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  let g : W.toScheme ⟶ Y := (i ∣_ V) ≫ (f ∣_ U) ≫ U.ι
  have fact : g = W.ι ≫ i ≫ f := by
    unfold g
    rw [morphismRestrict_ι,← Category.assoc,morphismRestrict_ι,Category.assoc]
  have inc : Set.range g ⊆ Set.range (i ≫ f).imageι := by
    rw [range_imageι_eq_closure_range,fact]
    rintro _ ⟨z,rfl⟩
    exact subset_closure ⟨W.ι z,rfl⟩
  have emb : Topology.IsEmbedding (fun z => g z) :=
    (U.ι.isEmbedding.comp (f ∣_ U).isEmbedding).comp (i ∣_ V).isEmbedding
  have eq : topologicalKrullDim (Set.range g) = 2 :=
    (emb.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.trans
      ((topologicalKrullDim_eq_of_isOpen k S (i ≫ f ≫ s) _ W.isOpen ne).symm.trans d)
  have lower := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_le_of_subset inc
  rw [eq,surface_range_eq (i ≫ f).imageι] at lower
  exact le_antisymm ((MMP.Mori.topologicalKrullDim_image_le s (i ≫ f)).trans_eq d) lower

/-- The actual square of the tangent class on the exceptional plane
is four. Thus a map inducing the class cannot contract that plane. -/
theorem plane_not_contracted (s : Y ⟶ Spec (.of k)) [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _)
    (q : Z ⟶ Spec (.of k)) [IsProper q] (j : blowUp p.ker ⟶ Z) [IsProper j]
    (tri : j ≫ q = blowUpToBase p.ker ≫ s)
    (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (h : Y.picardGroup)
    (pol : schemePullbackClassHom j (pointLineClass L) =
      schemePullbackClassHom (blowUpToBase p.ker) h - (2 : ℤ) • picardClass (exceptionalIdeal p.ker)) :
    ¬ topologicalKrullDim ((exceptionalIdeal p.ker).subschemeι ≫ j).image < 2 := by
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let r := projToSpecCoeff k 2
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  letI : IsIntegral P := (plane_surface k).1.toIsVariety.toIsIntegral
  letI : IsProper r := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  obtain ⟨e,w,⟨twist⟩⟩ := exceptional_plane s p hp
  let i := e.hom ≫ E.subschemeι
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (e.hom ≫ E.subschemeι))
  have along : i ≫ f = r ≫ p := (Category.assoc _ _ _).trans w
  have face : (i ≫ j) ≫ q = r := by
    rw [Category.assoc,tri,← Category.assoc]
    change (i ≫ f) ≫ s = r
    rw [along,Category.assoc,hp,Category.comp_id]
  intro small
  have inc : Set.range (i ≫ j) ⊆ Set.range (E.subschemeι ≫ j) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨e.hom z,rfl⟩
  have low := (scheme_image_dim_mono _ _ inc).trans_lt small
  let F := DelPezzo.CubicPicard.form r (plane_surface k)
  let a := schemePullbackClassHom (i ≫ j) (pointLineClass L)
  let b := planeTwistClass k 1
  have aa : F a a = 0 := square_zero_of_image_small r (plane_surface k).2.2 q (i ≫ j) face L low
  have ab : a = (2 : ℤ) • b := by
    unfold a
    rw [← pull_comp,pol]
    exact conic_restriction p i along twist h
  have bb : F b b = 1 := plane_square k
  rw [ab,map_zsmul F,AddMonoidHom.zsmul_apply,map_zsmul (F b),bb] at aa
  exact (by decide : ¬ (2 : ℤ) • ((2 : ℤ) • (1 : ℤ)) = 0) aa

/-- If the projection contracts a surface then its blowdown is a surface. -/
theorem contracted_surface_image [IsLocallyNoetherian Y] [IsIntegral S]
    (s : Y ⟶ Spec (.of k)) [IsProper s] (I : Y.IdealSheafData)
    [IsIntegral (exceptionalIdeal I).subscheme] (dE : topologicalKrullDim (exceptionalIdeal I).subscheme = 2)
    (j : blowUp I ⟶ Z) [IsProper j]
    (plane : ¬ topologicalKrullDim ((exceptionalIdeal I).subschemeι ≫ j).image < 2)
    (i : S ⟶ blowUp I) [IsClosedImmersion i] (d : topologicalKrullDim S = 2)
    (small : topologicalKrullDim (i ≫ j).image < 2) :
    topologicalKrullDim (i ≫ blowUpToBase I).image = 2 := by
  let E := exceptionalIdeal I
  apply image_off_exceptional s I i d
  intro inc
  have rng : (i.ker.support : Set (blowUp I)) = Set.range i :=
    i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq
  have eq := surface_support_eq i.ker E (Section.surface_image_dim i d) dE.le (rng.le.trans inc)
  have sub : Set.range (E.subschemeι ≫ j) ⊆ Set.range (i ≫ j) := by
    rintro _ ⟨z,rfl⟩
    have mem : E.subschemeι z ∈ Set.range i := by
      rw [← rng,eq]
      exact z.2
    obtain ⟨x,hx⟩ := mem
    exact ⟨x,congrArg (fun y => j y) hx⟩
  exact plane ((scheme_image_dim_mono _ _ sub).trans_lt small)

end FanoThreefolds.PanelE.GenusBound.Point
