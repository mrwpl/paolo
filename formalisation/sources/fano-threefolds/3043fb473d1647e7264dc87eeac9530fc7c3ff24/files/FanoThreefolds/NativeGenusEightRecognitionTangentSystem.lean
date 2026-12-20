import FanoThreefolds.NativeGenusEightRecognitionTriplePoint
import FanoThreefolds.NativeGenusBoundGeneratedMap
import FanoThreefolds.NativeGenusEightRecognitionPointData
import FanoThreefolds.NativeGenusEightRecognitionSquareBound

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition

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
/-- The generating double-point system has exactly six sections, and
restriction to the exceptional divisor loses none of them. -/
theorem tangent_counts (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : ∀ a b c e m r : ℤ,
      picardIntersection k q (𝟙 X) 3 dx.le ![a • H-b • E,c • H-e • E,m • H-r • E] =
        a*c*m*14 - b*e*r)
    (drop : sections q (H-(3 : ℤ) • E-E) < sections q (H-(3 : ℤ) • E) →
      GenusBound.Line.PrimeMember X (H-(3 : ℤ) • E))
    (cost : sections q (H-(2 : ℤ) • E) ≤ sections q (H-(3 : ℤ) • E) + 6)
    (nef : MMP.Mori.IsNef k q (picardRep (H-(2 : ℤ) • E))) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    let M := sheafDual (canonicalBundle q)
    pointLineClass M = H-(2 : ℤ) • E →
    6 ≤ Module.finrank k (globalSectionsOverField k q M) →
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) →
    sections q (H-(3 : ℤ) • E) = 0 ∧
    sections q (H-(2 : ℤ) • E) = 6 ∧
    Module.finrank k (globalSectionsOverField k q M) = 6 ∧
    picardIntersection k q (𝟙 X) 3 dx.le ![pointLineClass M,pointLineClass M,pointLineClass M] = 6 := by
  letI inv := PanelG.threefoldAnticanonicalInvertible q dx
  intro M cls sz gen
  let r := Module.finrank k (globalSectionsOverField k q M)
  obtain ⟨j,hj,tri,⟨pol⟩,_⟩ := generated_map q M (r-1) (by unfold r; omega) gen
  letI := hj
  have stop := triple_point_bound q dx H E cub drop j tri pol nef cls
  have rank : sections q (H-(2 : ℤ) • E) =
      (Module.finrank k (globalSectionsOverField k q M) : ℤ) := by
    rw [← cls]
    exact sections_global q M
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 inv)
  refine ⟨by omega, by omega, by omega, ?_⟩
  have one : pointLineClass M = (1 : ℤ) • H - (2 : ℤ) • E :=
    cls.trans (congrArg (· - (2 : ℤ) • E) (one_smul ℤ H).symm)
  rw [one]
  exact (cub 1 2 1 2 1 2).trans (by decide)

set_option maxHeartbeats 850000 in
theorem square_lower (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 14)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥) :
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    20 ≤ sections (blowUpToBase p.ker ≫ s) ((2 : ℤ) • markedClass p h 1 2) := by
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
  have num : 2 * sections s ((2 : ℤ) • h) = 5*14 + 10 := by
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
  change 20 ≤ sections (f ≫ s) _
  omega

set_option maxRecDepth 4800 in
set_option maxHeartbeats 1700000 in
/-- The complete tangent system and its first two section ranks on the
point blowup. The comparison takes place on the given threefold. -/
theorem tangent_system (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 14)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3) :
    let q := blowUpToBase p.ker ≫ s
    let M := sheafDual (canonicalBundle q)
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let t := markedClass p h 1 2
    (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) →
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) →
    pointLineClass M = t ∧ sections q (markedClass p h 1 3) = 0 ∧ sections q t = 6 ∧
    sections q ((2 : ℤ) • t) = 20 ∧
    ∃ j : blowUp p.ker ⟶ AlgebraicGeometry.Proj (polyGrading k 5), IsProper j ∧
      j ≫ projToSpecCoeff k 5 = q ∧ LowGenus.CompletePolarization q j ∧
      ∃ F : polyGrading k 5 2, F ≠ 0 ∧ PanelG.RegularCut.equationIdeal F ≤ j.ker := by
  intro q M
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  intro h t e gen
  let b := schemePullbackClassHom (blowUpToBase p.ker) h
  let d := picardClass (exceptionalIdeal p.ker)
  have mark (r : ℤ) : markedClass p h 1 r = b-r • d :=
    congrArg (· - r • d) (one_smul ℤ b)
  obtain ⟨cls,lower,nef,prod,drop,cost⟩ := point_data s dim v p hp nz dx M e gen
  obtain ⟨z,sz,rank,cube⟩ := tangent_counts q dx b d prod (drop 3) cost nef cls lower gen
  have prm : GenusBound.Line.PrimeMember (blowUp p.ker) (pointLineClass M) := by
    rw [cls]
    apply drop 2
    have eq : b-(2 : ℤ) • d-d = b-(3 : ℤ) • d := by
      rw [show (3 : ℤ) = 2 + 1 by decide,add_smul,one_smul,← sub_sub]
    change sections q (b - (2 : ℤ) • d - d) < sections q (b - (2 : ℤ) • d)
    rw [eq,z,sz]
    decide
  have ct : pointLineClass M = t := cls.trans (mark 2).symm
  have n : sections q (pointLineClass M) = 6 := (congrArg (sections q) cls).trans sz
  obtain ⟨j,hj,tri,⟨pol⟩,bij⟩ := generated_map q M 5 rank gen
  letI := hj
  have sq : sections q ((2 : ℤ) • pointLineClass M) ≤ 20 :=
    square_upper q dx j tri pol prm n cube
  refine ⟨ct,(congrArg (sections q) (mark 3)).trans z,(congrArg (sections q) (mark 2)).trans sz,
    le_antisymm ?_ (square_lower s dim v p hp nz),j,hj,tri,⟨tri,⟨pol⟩,bij⟩,
    quadric_of_bound q M j tri pol sq⟩
  rw [← ct]
  exact sq

end FanoThreefolds.PanelE.GenusEightRecognition
