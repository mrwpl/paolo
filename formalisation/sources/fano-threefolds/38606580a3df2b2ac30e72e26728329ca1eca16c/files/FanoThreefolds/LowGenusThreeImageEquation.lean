import FanoThreefolds.LowGenusTargets
import FanoThreefolds.PanelEGenusThreeImage
import FanoThreefolds.DoubleSolidGenerationFinite

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- The actual integral image of the degree-two complete genus-three map is the
closed subscheme defined by one nonzero homogeneous quadratic equation. -/
theorem degreeTwoQuadricEquation {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) (v : AtVolume s dx 4)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (c : CompletePolarization s j)
    [IsIntegral X] [IsIntegral j.ker.subscheme] (p : X ⟶ j.ker.subscheme)
    [IsFinite p] [IsDominant p] (factor : p ≫ j.ker.subschemeι = j) (two : degreeOver p = 2) :
    ∃ F : polyGrading k 4 2, F.val ≠ 0 ∧ j.ker = PanelG.quadricThreefoldIdeal k F := by
  let i := j.ker.subschemeι
  let q := i ≫ projToSpecCoeff k 4
  let T := twistingSheaf (polyGrading k 4) 1
  let L := restrictedTwist i 1
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dx
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 4))
  letI : Stacks.Ample.IsInvertibleModule _ L := doubleQuadricTwistInvertible i 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback p).obj L) :=
    isInvertible_pullbackObj p L
  obtain ⟨base,⟨polar⟩,_⟩ := c
  have triangle : p ≫ q = s := by
    change p ≫ i ≫ projToSpecCoeff k 4 = s
    rw [← Category.assoc, factor, base]
  let isom : (Scheme.Modules.pullback p).obj L ≅ A :=
    (Scheme.Modules.pullbackComp p i).app T ≪≫ (Scheme.Modules.pullbackCongr factor).app T ≪≫ polar
  have dy := (topologicalKrullDim_eq_of_isFinite_of_isDominant p).symm.trans dx
  have hvol : selfIntersectionNumber k s (𝟙 X) 3 dx.le A = 4 := v.2.2.2
  have hcube : selfIntersectionNumber k s (𝟙 X) 3 dx.le ((Scheme.Modules.pullback p).obj L) = 4 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dx.le
      (fun _ => (Scheme.Modules.pullback p).obj L) (fun _ => A) (fun _ => ⟨isom⟩)).trans hvol
  have product := selfIntersectionNumber_pullback_of_isDominant k s q p triangle 3 dx dy L
  have imageCube : selfIntersectionNumber k q (𝟙 _) 3 dy.le L = 2 := by
    rw [hcube, two] at product
    omega
  obtain ⟨F, nonzero, eqn⟩ := exists_equation_of_embedded_cube i dy 2 imageCube
  exact ⟨F, nonzero, j.ker.ker_subschemeι.symm.trans eqn⟩

/-- Over the smooth image quadric the given degree-two map is finite flat of
constant rank two, including at the branch points. -/
theorem degreeTwoFlatRank {k : Type u} [Field k] {X Q : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (q : Q ⟶ Spec (.of k)) [Smooth s] [Smooth q]
    [IsIntegral X] [IsIntegral Q] (p : X ⟶ Q) [IsFinite p] [IsDominant p]
    (two : degreeOver p = 2) : Flat p ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank p 2 := by
  letI : Flat p := doubleSolidFlat_of_finiteDominant s q p
    (isRegularLocalRing_stalk_of_smooth_over_field s) (isRegularLocalRing_stalk_of_smooth_over_field q)
  letI : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian q
  letI : Stacks.Morphisms.IsFiniteLocallyFree p :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  have rank := Stacks.Morphisms.isFiniteLocallyFreeOfRank_degreeOver p
  exact ⟨inferInstance, two ▸ rank⟩

end FanoThreefolds.PanelE.LowGenus
