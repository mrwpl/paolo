import FanoThreefolds.LowGenusNumerics
import FanoThreefolds.LowGenusFormRestriction
import FanoThreefolds.LowGenusCompleteSystem
import FanoThreefolds.PanelBEmbeddingQuadrics

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)

theorem rankRestrictedTwist {m : ℕ} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (c : CompletePolarization s j) (n : ℤ) :
    let A := sheafDual (canonicalBundle s)
    letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s hd
    Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k m) (PanelG.RegularCut.cutTwist j n)) =
      Module.finrank k (globalSectionsOverField k s (Stacks.Ample.tensorPowModule X A n)) := by
  intro A
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s hd
  obtain ⟨base,⟨pol⟩,_⟩ := c
  rw [base]
  exact (finrank_globalSectionsOverField k s _).trans
    ((finrank_cohomologyOverField_eq_of_iso k s (PanelB.polynomialPullbackTwistPower j A pol n) 0).trans
      (finrank_globalSectionsOverField k s _).symm)

/-- A quadric and a seven-dimensional space of cubics vanish on the actual genus-four image.
This holds on the finite image before resolving the degree alternative. -/
theorem genusFourEquations (v : AtVolume s hd 6)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) (c : CompletePolarization s j) :
    (∃ q : polyGrading k 5 2, q.val ≠ 0 ∧ PanelG.RegularCut.equationIdeal q ≤ j.ker) ∧
    ∃ B : Fin 7 → polyGrading k 5 3, LinearIndependent k B ∧
      ∀ i, PanelG.RegularCut.equationIdeal (B i) ≤ j.ker := by
  letI : IsProper (j ≫ projToSpecCoeff k 5) := c.1.symm ▸ inferInstanceAs (IsProper s)
  obtain ⟨_,sq,cu⟩ := sectionRanks s hd v
  have sqdim := rankRestrictedTwist s hd j c 2
  have cudim := rankRestrictedTwist s hd j c 3
  have ambient2 : Module.finrank k (polyGrading k 5 2) = 21 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 6) k 2) = 21
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  have ambient3 : Module.finrank k (polyGrading k 5 3) = 56 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 6) k 3) = 56
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  obtain ⟨Q,hQ,onQ⟩ := existsIndependentEquations j 2 1 (by decide) (by
    change 1 + Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 5)
      (PanelG.RegularCut.cutTwist j (2 : ℤ))) ≤ _
    rw [sqdim,ambient2]; omega)
  refine ⟨⟨Q 0,?_,onQ 0⟩,existsIndependentEquations j 3 7 (by decide) (by
    change 7 + Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 5)
      (PanelG.RegularCut.cutTwist j (3 : ℤ))) ≤ _
    rw [cudim,ambient3]; omega)⟩
  exact fun he => (hQ.ne_zero 0) (Subtype.ext he)

/-- The degree-eight complete map always carries a three-dimensional space of quadrics
vanishing on its scheme image. No smooth intermediate quadric is used. -/
theorem genusFiveEquations (v : AtVolume s hd 8)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (c : CompletePolarization s j) :
    ∃ B : Fin 3 → polyGrading k 6 2, LinearIndependent k B ∧
      ∀ i, PanelG.RegularCut.equationIdeal (B i) ≤ j.ker := by
  letI : IsProper (j ≫ projToSpecCoeff k 6) := c.1.symm ▸ inferInstanceAs (IsProper s)
  obtain ⟨_,sq,_⟩ := sectionRanks s hd v
  have dim := rankRestrictedTwist s hd j c 2
  have ambient : Module.finrank k (polyGrading k 6 2) = 28 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 7) k 2) = 28
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]; decide
  apply existsIndependentEquations j 2 3 (by decide)
  change 3 + Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k 6)
    (PanelG.RegularCut.cutTwist j (2 : ℤ))) ≤ _
  rw [dim,ambient]
  omega

end FanoThreefolds.PanelE.LowGenus
