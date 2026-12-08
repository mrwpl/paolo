import FanoThreefolds.PanelEDoubleQuadricRamification
import FanoThreefolds.PanelERamificationPicard
import FanoThreefolds.PanelECompleteSystem

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one iSup_basicOpen_X_eq_top)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

/-- The smooth double cover branched on a smooth quartic section of the quadric,
with the hyperplane pulled back to the originally supplied source. -/
theorem smoothDoubleQuadricStatement_proved : SmoothDoubleQuadricStatement.{u} := by
  intro k _ _ _ Q j _ F nz ker sm b hb smoothB X π _ _ alg
  let q := j ≫ projToSpecCoeff k 4
  let s := π ≫ q
  let D := doubleQuadricBranchIdeal j b
  let R := (D.comap π).radical
  obtain ⟨pQ,sQ,iQ,dQ,properQ,_,_,_,_,aQ,_⟩ :=
    PanelG.smoothQuadricThreefold_proved k Q j F nz ker sm
  letI : IsProjectiveVariety k q := pQ
  letI : IsProper q := properQ
  letI : IsIntegral Q := iQ
  letI : Smooth q := sQ
  obtain ⟨pX,sX,iX,dX,properX,_,_,_,_,_,aX,_⟩ :=
    doubleQuadricPolarizationIndex j F nz ker sm b hb smoothB π alg
  letI : IsProjectiveVariety k s := pX
  letI : IsProper s := properX
  letI : IsIntegral X := iX
  letI : Smooth s := sX
  obtain ⟨cart,_,ample,_,intR,_⟩ :=
    doubleQuadricRamificationSurface j q π b hb alg smoothB dQ aQ aX
  letI : Stacks.Divisors.IsEffectiveCartierDivisor R := cart
  letI : IsIntegral R.subscheme := intR
  exact doubleQuadricConclusion_of_branch_restriction j F nz ker sm b hb smoothB π alg
    (fun h => RamificationPicard.injective_ramificationFirstThickening s dX R ample h)
    (RamificationPicard.injective_ramificationRestriction s dX R ample (inferInstance : Nonempty R.subscheme))

/-- Both supplied models, over their respective original fields. -/
theorem genusThreeConstructionStatement_proved : GenusThreeConstructionStatement.{u} :=
  ⟨smoothQuarticThreefoldStatement_proved, smoothDoubleQuadricStatement_proved⟩

/-- All five anticanonical sections generate on the original smooth double
quadric. Its given finite morphism to the quadric has function-field degree two. -/
theorem smoothDoubleQuadric_anticanonicalLinearSystem
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Q X : Scheme.{u}}
    (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 2) (nz : F.val ≠ 0) (ker : j.ker = PanelG.quadricThreefoldIdeal k F)
    (sm : Smooth (j ≫ projToSpecCoeff k 4)) (b : Γ(restrictedTwist j 4,⊤)) (hb : b ≠ 0)
    (smoothB : Smooth ((doubleQuadricBranchIdeal j b).subschemeι ≫ j ≫ projToSpecCoeff k 4))
    (π : X ⟶ Q) [IsFinite π] [Flat π] (alg : HasDoubleQuadricAlgebra j π b) :
    let s := π ≫ j ≫ projToSpecCoeff k 4
    let A := sheafDual (canonicalBundle s)
    Module.finrank k (globalSectionsOverField k s A) = 5 ∧
      Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) ∧
      ∃ (_ : IsIntegral Q) (_ : IsIntegral X) (_ : IsDominant π), degreeOver π = 2 := by
  let s := π ≫ j ≫ projToSpecCoeff k 4
  let A := sheafDual (canonicalBundle s)
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let T : P.Modules := twistingSheaf (polyGrading k 4) 1
  obtain ⟨pX,sX,iX,dX,_,_,_,a,_,⟨e⟩,_,amp,_,vol,_⟩ :=
    doubleQuadricPolarizationIndex j F nz ker sm b hb smoothB π alg
  letI : IsProjectiveVariety k s := pX
  letI : Smooth s := sX
  letI : IsIntegral X := iX
  letI : Stacks.Ample.IsInvertibleModule X A := a
  have num := anticanonicalVolume_eq_twice_sections_sub_six s dX A (Iso.refl A) amp
  have four : selfIntersectionNumber k s (𝟙 X) 3 dX.le A = 4 := vol
  rw [four] at num
  change Module.finrank k (globalSectionsOverField k s A) = 5 ∧ _
  refine ⟨by omega, ?_, ?_⟩
  · let f := π ≫ j
    let pol : (Scheme.Modules.pullback f).obj T ≅ A :=
      (Scheme.Modules.pullbackComp π j).symm.app T ≪≫ e.symm
    apply generatesStalks_of_forall_exists_mem_nonvanishingLocus A id
    intro x
    obtain ⟨v,hv⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show f x ∈ ⨆ v : Fin 5, AlgebraicGeometry.Proj.basicOpen (polyGrading k 4) (MvPolynomial.X v)
        from (iSup_basicOpen_X_eq_top k 4).ge (Set.mem_univ _))
    let h : polyGrading k 4 1 := ⟨MvPolynomial.X v, X_mem_one k 4 v⟩
    let t : Γ(T,⊤) := degreeSection (polyGrading k 4) 1 h
    have ht : f x ∈ Stacks.Ample.nonvanishingLocus T t :=
      (Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
        (polyGrading k 4) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 5) k)
        (d := 1) Nat.one_pos 1 h).ge hv
    let w := pullbackGlobalSections f T t
    have hw := (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections f T t).le ht
    exact ⟨pol.hom.app ⊤ w, (Stacks.Ample.nonvanishingLocus_congr pol w).ge hw⟩
  · letI : IsIntegral Q := (PanelG.smoothQuadricThreefold_proved k Q j F nz ker sm).2.2.1
    letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := doubleQuadricRankTwo j b π alg
    obtain ⟨v, projection_eq⟩ := doubleQuadricIso j b π alg
    letI := doubleQuadricCyclicInvertible j (-2)
    letI : Surjective (doubleQuadricProjection j b) := MMP.Mori.surjective_cyclicCoverToBase _ 2 _ (by decide)
    letI : Surjective π := projection_eq ▸ inferInstanceAs (Surjective (v.hom ≫ doubleQuadricProjection j b))
    exact ⟨inferInstance, iX, inferInstance, (Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank π 2).symm⟩

end FanoThreefolds.PanelE
