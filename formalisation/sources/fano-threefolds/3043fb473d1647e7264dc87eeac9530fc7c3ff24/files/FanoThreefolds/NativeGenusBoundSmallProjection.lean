import FanoThreefolds.NativeGenusBoundNoSurfaceDrop
import FanoThreefolds.NativeGenusBoundSmallCriterion
import FanoThreefolds.NativeGenusBoundNormalizeMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {m n : ℕ}

private theorem no_drop_factor (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (r : Z ⟶ Spec (.of k)) [LocallyOfFiniteType r] (g : X ⟶ Z) [IsProper g]
    (v : Z ⟶ Y) [IsProper v] (nd : NoSurfaceDrop (g ≫ v)) : NoSurfaceDrop g := by
  intro S hs i hi d
  let a := i ≫ g
  letI : IsIntegral a.image := Stacks.Chow.isIntegral_image a
  have sub : Set.range (i ≫ g ≫ v) ⊆ Set.range (a.imageι ≫ v) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨a.toImage x,?_⟩
    change v ((a.toImage ≫ a.imageι) x) = v (a x)
    rw [a.toImage_imageι]
  have lower := (scheme_image_dim_mono _ _ sub).trans
    (MMP.Mori.topologicalKrullDim_image_le s (a.imageι ≫ v))
  exact le_antisymm ((MMP.Mori.topologicalKrullDim_image_le r a).trans_eq d)
    ((nd S i d).symm.le.trans lower)

/-- Compare a finite normal birational model with the specified normalization. -/
private theorem normalization_comparison [IsIntegral Z] [IsNormal Z]
    (s : Y ⟶ Spec (.of k)) [hy : IsVariety k s] (dy : topologicalKrullDim Y = 3)
    (ν : Z ⟶ Y) [IsFinite ν] (bir : IsBirational ν) :
    ∃ (h : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite)
      (e : Z ≅ Y.normalizationScheme h), e.hom ≫ Y.normalization h = ν := by
  letI : IsIntegral Y := hy.toIsIntegral
  letI : IsDominant ν := bir.isDominant
  let h := MMP.finite_irreducibleComponents_of_isIntegral Y
  let N := Y.normalizationScheme h
  let v : N ⟶ Y := Y.normalization h
  have norm := MMP.Threefold.normalization_spec s
  letI : IsIntegral N := norm.1.1.toIsIntegral
  letI : IsNormal N := norm.1.2.1
  letI : IsFinite v := norm.1.2.2.1
  have bv : IsBirational v := Scheme.isBirational_normalization Y h
  letI : IsDominant v := bv.isDominant
  have dn : topologicalKrullDim N = 3 :=
    (topologicalKrullDim_eq_of_isFinite_of_isDominant v).trans dy
  obtain ⟨a,eq,-⟩ := norm.2.2.1 Z ν
  letI : IsFinite (a ≫ v) := by rw [eq]; infer_instance
  letI : IsFinite a := IsFinite.of_comp a v
  have ba : IsBirational a := by
    refine isBirational_of_comp_of_isBirational a v (by rwa [eq]) bv ?_
    rw [genericPoints_eq_singleton,genericPoints_eq_singleton]
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    refine ⟨fun hz => eq_genericPoint_of_map_eq_genericPoint_of_dim_eq (d := 3) v
      v.isClosedMap dn dy hz,?_⟩
    rintro rfl
    exact map_genericPoint_of_isDominant v
  letI : IsIso a := isIso_of_isIntegralHom_of_isBirational_of_isNormal a ba
  exact ⟨h,asIso a,eq⟩

/-- A small contraction over the given field with the full factorization
and a comparison over the scheme image with its actual normalization. -/
def SmallFactorization (q : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) : Prop :=
  ∃ (Z : Scheme.{u}) (ν : Z ⟶ j.image) (g : X ⟶ Z),
    let r := ν ≫ j.imageι ≫ projToSpecCoeff k m
    IsProjectiveVariety k r ∧ IsNormal Z ∧ topologicalKrullDim Z = 3 ∧
    IsFinite ν ∧ IsBirational ν ∧ IsProper g ∧ IsBirational g ∧
    g ≫ ν = j.toImage ∧ g ≫ ν ≫ j.imageι = j ∧ g ≫ r = q ∧ MMP.Flips.IsSmall k r q g ∧
    ∃ (h : ∀ U : j.image.Opens, IsCompact (U : Set j.image) → (irreducibleComponents U).Finite)
      (e : Z ≅ j.image.normalizationScheme h), e.hom ≫ j.image.normalization h = ν

private theorem projective_image [IsIntegral X]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j] :
    IsProjectiveVariety k (j.imageι ≫ projToSpecCoeff k m) := by
  let S := Spec (.of k)
  let e := (polynomialComparison k m).iso
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI : IsVariety k (j.imageι ≫ projToSpecCoeff k m) := {}
  have tri : e.hom ≫ projToSpecCoeff k m = (projectiveSpaceOver m S ↘ S) :=
    (polynomialComparison k m).toBase
  refine (isProjectiveVariety_iff k _).mpr ⟨inferInstance,m,j.imageι ≫ e.inv,inferInstance,?_⟩
  rw [Category.assoc,← tri,e.inv_hom_id_assoc]

set_option maxHeartbeats 450000 in
theorem small_factorization (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q] [Smooth q]
    (d : topologicalKrullDim X = 3)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = q) (dy : topologicalKrullDim j.image = 3)
    (bir : IsBirational j.toImage) (nd : NoSurfaceDrop j) : SmallFactorization q j := by
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI nx : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field q)
  let s := j.imageι ≫ projToSpecCoeff k m
  letI : IsIntegral j.image := Stacks.Chow.isIntegral_image j
  letI : IsProjectiveVariety k s := projective_image j
  letI : IsProper j.toImage := Stacks.Chow.isProper_toImage j
  obtain ⟨Z,ν,g,vz,nz,dz,fin,bn,prop,bg,fac⟩ := normalize_proper_birational s dy j.toImage bir
  let r := ν ≫ s
  letI : IsVariety k r := vz.toIsVariety
  letI : IsIntegral Z := vz.toIsVariety.toIsIntegral
  letI := nz
  letI := fin
  letI := prop
  have comp : g ≫ ν ≫ j.imageι = j := by rw [← Category.assoc,fac,j.toImage_imageι]
  have overk : g ≫ r = q := by
    change g ≫ ν ≫ j.imageι ≫ projToSpecCoeff k m = _
    rw [← Category.assoc,fac,← Category.assoc,j.toImage_imageι,tri]
  have drop := no_drop_factor (projToSpecCoeff k m) r g (ν ≫ j.imageι) (by rwa [comp])
  have hx : MMP.Mori.IsNormalVariety k (g ≫ r) := by rw [overk]; exact ⟨vx.toIsVariety,nx⟩
  have small := small_of_surfaces r ⟨vz.toIsVariety,nz⟩ dz g hx d bg drop
  rw [overk] at small
  exact ⟨Z,ν,g,vz,nz,dz,fin,bn,prop,bg,fac,comp,overk,small,normalization_comparison s dy ν bn⟩

/-- In genus at least ten the complete anticanonical projection on the
point blowup contracts no divisors and is small over its normalized image. -/
theorem exists_small_projection [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n) :
    ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
      let q := blowUpToBase p.ker ≫ s
      IsProjectiveVariety k q ∧ Smooth q ∧ topologicalKrullDim (blowUp p.ker) = 3 ∧
      ∃ (m : ℕ) (j : blowUp p.ker ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))),
        IsProper j ∧ j ≫ projToSpecCoeff k (m+6) = q ∧
        Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ sheafDual (canonicalBundle q)) ∧
        Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)) ∧
        topologicalKrullDim j.image = 3 ∧ IsBirational j.toImage ∧ NoSurfaceDrop j ∧
        SmallFactorization q j := by
  obtain ⟨p,hp,cl,nz,proj,sm,d,_,_,_,m,j,proper,_,_,tri,pol,full,_,dy,bir,nd⟩ :=
    exists_surface_preserving_projection s dim v large
  letI := proj
  letI := sm
  letI := proper
  exact ⟨p,hp,cl,nz,proj,sm,d,m,j,proper,tri,pol,full,dy,bir,nd,
    small_factorization _ d j tri dy bir nd⟩

end FanoThreefolds.PanelE.GenusBound.Point
