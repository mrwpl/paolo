import FanoThreefolds.NativeGenusSixRecognitionTriplePoint
import FanoThreefolds.NativeGenusBoundGeneratedMap
import FanoThreefolds.NativeGenusSixRecognitionPointData
import FanoThreefolds.NativeGenusSixRecognitionSquareBound

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance systemTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}


set_option maxHeartbeats 1200000 in
/-- The generating double-point system has four sections and restriction
to the exceptional plane kills no nonzero section. -/
theorem tangent_counts (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : ∀ a b c e m r : ℤ,
      picardIntersection k q (𝟙 X) 3 dx.le ![a • H-b • E,c • H-e • E,m • H-r • E] =
        a*c*m*10 - b*e*r)
    (drop : ∀ r : ℕ, sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) →
      GenusBound.Line.PrimeMember X (H-(r : ℤ) • E))
    (nef : MMP.Mori.IsNef k q (picardRep (H-(2 : ℤ) • E))) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    let M := sheafDual (canonicalBundle q)
    pointLineClass M = H-(2 : ℤ) • E →
    4 ≤ Module.finrank k (globalSectionsOverField k q M) →
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) →
    sections q (H-(4 : ℤ) • E) = 0 ∧ sections q (H-(3 : ℤ) • E) = 0 ∧
    sections q (H-(2 : ℤ) • E) = 4 ∧
    Module.finrank k (globalSectionsOverField k q M) = 4 ∧
    picardIntersection k q (𝟙 X) 3 dx.le ![pointLineClass M,pointLineClass M,pointLineClass M] = 2 ∧
    sections q ((2 : ℤ) • pointLineClass M) ≤ 10 := by
  letI inv := PanelG.threefoldAnticanonicalInvertible q dx
  intro M cls sz gen
  let r := Module.finrank k (globalSectionsOverField k q M)
  obtain ⟨j,hj,tri,⟨pol⟩,_⟩ := generated_map q M (r-1) (by unfold r; omega) gen
  letI := hj
  have zero4 := triple_point_bound q dx H E cub nef 4 (by decide)
  have stop := triple_point_bound q dx H E cub nef 3 (by decide)
  have rank : sections q (H-(2 : ℤ) • E) =
      (Module.finrank k (globalSectionsOverField k q M) : ℤ) := by
    rw [← cls]
    exact sections_global q M
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 inv)
  have ord : 4 ≤ sections q (H-(2 : ℤ) • E) := by rw [rank]; omega
  have prm : GenusBound.Line.PrimeMember X (pointLineClass M) := by
    rw [cls]
    apply drop 2
    have eq : H-(2 : ℤ) • E-E = H-(3 : ℤ) • E := by
      rw [show (3 : ℤ) = 2 + 1 by decide,add_smul,one_smul,← sub_sub]
    change sections q (H - (2 : ℤ) • E - E) < sections q (H - (2 : ℤ) • E)
    rw [eq]
    rw [stop]
    exact lt_of_lt_of_le (by decide) ord
  have cube : picardIntersection k q (𝟙 X) 3 dx.le ![pointLineClass M,pointLineClass M,pointLineClass M] = 2 := by
    have one : pointLineClass M = (1 : ℤ) • H - (2 : ℤ) • E :=
      cls.trans (congrArg (· - (2 : ℤ) • E) (one_smul ℤ H).symm)
    rw [one]
    exact (cub 1 2 1 2 1 2).trans (by decide)
  obtain ⟨ub,sq⟩ := square_upper q dx j tri pol prm cube
  have four := le_antisymm ((congrArg (sections q) cls).symm.le.trans ub) ord
  refine ⟨zero4,stop,four,?_,cube,sq⟩
  exact_mod_cast (rank.symm.trans four)

set_option maxHeartbeats 850000 in
theorem square_lower (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 10)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥) :
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    10 ≤ sections (blowUpToBase p.ker ≫ s) ((2 : ℤ) • markedClass p h 1 2) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  intro h
  have num : 2 * sections s ((2 : ℤ) • h) = 5*10 + 10 := by
    change 2 * sections s ((2 : ℤ) • pointLineClass (sheafDual (canonicalBundle s))) = _
    rw [sections_power]
    exact (sectionRanks s dim v).2.1
  let f := blowUpToBase p.ker
  let E := picardClass (exceptionalIdeal p.ker)
  have c : sections s ((2 : ℤ) • h) ≤ sections (f ≫ s)
      (schemePullbackClassHom f ((2 : ℤ) • h) - (4 : ℤ) • E) + 20 :=
    point_cost s p hp nz ((2 : ℤ) • h) 4
  have cls : (2 : ℤ) • markedClass p h 1 2 =
      schemePullbackClassHom f ((2 : ℤ) • h) - (4 : ℤ) • E := by
    change (2 : ℤ) • ((1 : ℤ) • schemePullbackClassHom f h - (2 : ℤ) • E) = _
    rw [map_zsmul]
    module
  rw [cls]
  change 10 ≤ sections (f ≫ s) _
  omega

set_option maxRecDepth 4800 in
set_option maxHeartbeats 1700000 in
/-- The complete tangent system and its first two section ranks on the
point blowup. The comparison takes place on the given threefold. -/
theorem tangent_system (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 10)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3) :
    let q := blowUpToBase p.ker ≫ s
    letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
    let M := sheafDual (canonicalBundle q)
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let t := markedClass p h 1 2
    (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) →
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) →
    pointLineClass M = t ∧ sections q (markedClass p h 1 4) = 0 ∧
    sections q (markedClass p h 1 3) = 0 ∧ sections q t = 4 ∧
    sections q ((2 : ℤ) • t) = 10 ∧
    picardIntersection k q (𝟙 _) 3 dx.le ![t,t,t] = 2 := by
  intro q M
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  intro h t e gen
  let b := schemePullbackClassHom (blowUpToBase p.ker) h
  let d := picardClass (exceptionalIdeal p.ker)
  have mark (r : ℤ) : markedClass p h 1 r = b-r • d :=
    congrArg (· - r • d) (one_smul ℤ b)
  obtain ⟨cls,lower,nef,prod,drop,_⟩ := point_data s dim v p hp nz dx M e gen
  obtain ⟨zero4,z,sz,_,cube,sq⟩ := tangent_counts q dx b d prod drop nef cls lower gen
  have ct : pointLineClass M = t := cls.trans (mark 2).symm
  rw [ct] at cube sq
  exact ⟨ct,(congrArg (sections q) (mark 4)).trans zero4,
    (congrArg (sections q) (mark 3)).trans z,(congrArg (sections q) (mark 2)).trans sz,
    le_antisymm sq (square_lower s dim v p hp nz),cube⟩

end FanoThreefolds.PanelE.GenusSixRecognition
