import FanoThreefolds.PanelGRegularCutTarget
import FanoThreefolds.QuadricsEquations
import FanoThreefolds.RecognitionPairKernel
import FanoThreefolds.PanelGLinearProof
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible

/-- A homogeneous equation as a section with the scalar action from the actual structure map. -/
noncomputable def formSection (k : Type u) [Field k] (N d : ℕ) :
    polyGrading k N d →ₗ[k]
      globalSectionsOverField k (projToSpecCoeff k N) (twistingSheaf (polyGrading k N) (d : ℤ)) where
  toFun F := degreeSection (polyGrading k N) d F
  map_add' := degreeSection_add k N d
  map_smul' a F := by
    let P := AlgebraicGeometry.Proj (polyGrading k N)
    let L : P.Modules := twistingSheaf (polyGrading k N) (d : ℤ)
    let act (b : Γ(P, ⊤)) (v : Γ(L, ⊤)) : Γ(L, ⊤) := b • v
    change degreeSection (polyGrading k N) d (a • F) =
      act (((Scheme.ΓSpecIso (.of k)).inv ≫ (projToSpecCoeff k N).appLE ⊤ ⊤ (by simp)).hom a)
        (degreeSection (polyGrading k N) d F)
    rw [ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar]
    exact (degreeSection_smul k N d a F).symm

variable {k : Type u} [Field k] {X : Scheme.{u}} {N : ℕ}
  (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))

noncomputable def restrictForms (d : ℕ) :
    polyGrading k N d →ₗ[k] globalSectionsOverField k (j ≫ projToSpecCoeff k N)
      (PanelG.RegularCut.cutTwist j (d : ℤ)) :=
  (recognitionRestriction (projToSpecCoeff k N) (twistingSheaf (polyGrading k N) (d : ℤ)) j).comp
    (formSection k N d)

theorem equationIdeal_le_iff {d : ℕ} (F : polyGrading k N d) :
    PanelG.RegularCut.equationIdeal F ≤ j.ker ↔ restrictForms j d F = 0 := by
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  let L : P.Modules := twistingSheaf (polyGrading k N) (d : ℤ)
  let z := degreeSection (polyGrading k N) d F
  have eq := pullbackGlobalSections_eq_pullbackSectionTop j L z
  have fac := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme P L z j).trans
    (factorsThrough_ideal_iff_ideal_le_ker (PanelG.RegularCut.equationIdeal F) j)
  exact fac.symm.trans ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩

private theorem independentKernelFamily {V W : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Finite k W]
    (f : V →ₗ[k] W) (r : ℕ) (bound : r + Module.finrank k W ≤ Module.finrank k V) :
    ∃ F : Fin r → V, LinearIndependent k F ∧ ∀ i, f (F i) = 0 := by
  have kernel := (PanelG.linearKernelBounds_proved k V W f).2.1
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (show r ≤ Module.finrank k (LinearMap.ker f) by omega)
  exact ⟨fun i => (v i).1, hv.map' (LinearMap.ker f).subtype (LinearMap.ker f).ker_subtype,
    fun i => (v i).2⟩

/-- A dimension difference supplies independent equations vanishing on the complete
scheme image, without requiring surjectivity of restriction in this degree. -/
theorem existsIndependentEquations [IsProper (j ≫ projToSpecCoeff k N)]
    (d r : ℕ) (_pos : 0 < r)
    (bound : r + Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k N)
      (PanelG.RegularCut.cutTwist j (d : ℤ))) ≤ Module.finrank k (polyGrading k N d)) :
    ∃ F : Fin r → polyGrading k N d, LinearIndependent k F ∧
      ∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker := by
  let p := j ≫ projToSpecCoeff k N
  let L := PanelG.RegularCut.cutTwist j (d : ℤ)
  letI : Module.Finite k (polyGrading k N d) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin (N+1)) k d)
  letI : Stacks.Ample.IsInvertibleModule X L := PanelG.RegularCut.cutTwistInvertible j _
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p L
  letI : FiniteDimensional k (globalSectionsOverField k p L) := recognitionSectionsFinite p L
  obtain ⟨F, ind, zero⟩ := independentKernelFamily (restrictForms j d) r bound
  exact ⟨F, ind, fun i => (equationIdeal_le_iff j (F i)).2 (zero i)⟩

end FanoThreefolds.PanelE.LowGenus
