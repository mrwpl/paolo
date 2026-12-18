import FanoThreefolds.NativeGenusBoundImageDegree
import FanoThreefolds.NativeGenusBoundResidualProducts
import FanoThreefolds.NativeGenusBoundTangentGeneration
import FanoThreefolds.NativeGenusBoundPointCube
import FanoThreefolds.NativeGenusBoundEmbedding

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.ProjectiveFromSections (GeneratesStalks)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open Flag LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance tangentProjectionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}

/-- Complete projection on the actual proper threefold, with the
polarization, the linear series and the degree-one map to its image. -/
def ProjectionSystem (q : X ⟶ Spec (.of k)) [IsProper q] (dx : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (n : ℕ) : Prop :=
  GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) ∧
    selfIntersectionNumber k q (𝟙 X) 3 dx.le M = 2 * (n : ℤ) ∧
    ∃ (m : ℕ) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))) (proper : IsProper j),
      letI := proper
      n ≤ m + 4 ∧ Module.finrank k (globalSectionsOverField k q M) = m + 7 ∧
      j ≫ projToSpecCoeff k (m+6) = q ∧ Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ M) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)) ∧
      NoTwoProducts j ∧ topologicalKrullDim j.image = 3 ∧ IsBirational j.toImage

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 500000 in
private theorem projection_of_residual [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 4 ≤ n)
    (f : X ⟶ Y) [IsProper f] [Surjective f] [IsIso f.c]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (dx : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)))
    (rank : n + 3 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M))
    (vol : selfIntersectionNumber k (f ≫ s) (𝟙 X) 3 dx.le M = 2 * (n : ℤ)) :
    ProjectionSystem (f ≫ s) dx M n := by
  let m := Module.finrank k (globalSectionsOverField k (f ≫ s) M) - 7
  have count : Module.finrank k (globalSectionsOverField k (f ≫ s) M) = m + 7 := by
    unfold m
    omega
  have bound : n ≤ m + 4 := by omega
  obtain ⟨j,hj,tri,⟨pol⟩,full⟩ := generated_map (f ≫ s) M (m+6) count gen
  letI := hj
  have no : NoTwoProducts j := residual_no_two_products s dim v f D j tri
    (whiskerRightIso pol (divisorSheaf D) ≪≫ e) full.1
  have bi := birational_small_cube (m := m) (f ≫ s) dx M vol (by omega) (by omega)
    j tri pol full.1 no
  exact ⟨gen,vol,m,j,hj,bound,count,tri,⟨pol⟩,full,no,bi⟩

set_option maxHeartbeats 650000 in
private theorem projection_at_point (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3)
    (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 4 ≤ n)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    (M : (blowUp p.ker).Modules) [hM : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) :
    ∃ (dx : topologicalKrullDim (blowUp p.ker) = 3) (proper : IsProper (blowUpToBase p.ker ≫ s)),
      letI := proper
      ProjectionSystem (blowUpToBase p.ker ≫ s) dx M n := by
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := variety.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase p.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase p.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  have dx := (Section.blowup_dimension s p.ker nz).trans dim
  let h₁ := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf Y.ringCatIsSheaf H).2 invH
  let h₂ := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 hM
  let a := Y.picardClass H h₁
  let b := (blowUp p.ker).picardClass M h₂
  have cls : b = schemePullbackClassHom f a - (2 : ℤ) • picardClass E :=
    residual_class f E H M e
  have hv : selfIntersectionNumber k s (𝟙 Y) 3 dim.le H = 2 * (n : ℤ) + 8 := v.2.2.2
  have rank : n + 3 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M) := by
    have cost : sections s a ≤ sections (f ≫ s) b + 4 := by
      rw [cls]
      exact tangent_sections s p hp nz a
    have base : sections s a = (Module.finrank k (globalSectionsOverField k s H) : ℤ) :=
      sections_global s H h₁
    have top : sections (f ≫ s) b = (Module.finrank k (globalSectionsOverField k (f ≫ s) M) : ℤ) :=
      sections_global (f ≫ s) M h₂
    have number := anticanonicalVolume_eq_twice_sections_sub_six s dim H (Iso.refl H) v.1
    rw [base,top] at cost
    omega
  have vol : selfIntersectionNumber k (f ≫ s) (𝟙 _) 3 dx.le M = 2 * (n : ℤ) := by
    calc
      _ = cube (f ≫ s) dx b := (class_cube (f ≫ s) dx M).symm
      _ = cube s dim a - 8 := by
        rw [cls]
        exact tangent_cube s dim p hp nz dx a
      _ = 2 * (n : ℤ) := by
        have eq : cube s dim a = 2 * (n : ℤ) + 8 := (class_cube s dim H).trans hv
        rw [eq]
        omega
  exact ⟨dx,inferInstance,projection_of_residual s dim v large f (E^2) dx M e gen rank vol⟩

/-- Starting with the intrinsic threefold in genus at least nine, there
is a rational point where the complete tangent system on the blowup is
generated and gives a birational morphism onto its actual scheme image. -/
theorem exists_tangent_projection (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 4 ≤ n) :
    ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
      ∃ (M : (blowUp p.ker).Modules) (hM : Stacks.Ample.IsInvertibleModule _ M),
        letI := hM
        Nonempty (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
          (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) ∧
        ∃ (dx : topologicalKrullDim (blowUp p.ker) = 3) (proper : IsProper (blowUpToBase p.ker ≫ s)),
          letI := proper
          ProjectionSystem (blowUpToBase p.ker ≫ s) dx M n := by
  obtain ⟨j,hj,c⟩ := embedded_at_volume s dim n v
  letI := hj
  obtain ⟨p,hp,cl,nz,M,hM,⟨e⟩,gen⟩ := tangent_generation s dim v j c
  letI := cl
  letI := hM
  exact ⟨p,hp,cl,nz,M,hM,⟨e⟩,projection_at_point s dim v large p hp nz M e gen⟩

end FanoThreefolds.PanelE.GenusBound.Point
