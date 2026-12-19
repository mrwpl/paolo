import FanoThreefolds.NativeGenusEightRecognitionPointData
import FanoThreefolds.NativeGenusBoundGeneratedMap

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
@[instance_reducible] noncomputable local instance levelTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

theorem marked_steps (f : X ⟶ Y) (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (H : Y.Modules) [iH : Stacks.Ample.IsInvertibleModule Y H]
    (M N : X.Modules) [im : Stacks.Ample.IsInvertibleModule X M]
    [iN : Stacks.Ample.IsInvertibleModule X N]
    (cm : pointLineClass M = schemePullbackClassHom f (pointLineClass H) - (2 : ℤ) • picardClass E)
    (cn : pointLineClass N = schemePullbackClassHom f (pointLineClass H) - picardClass E) :
    Nonempty (M ⊗ divisorSheaf E ≅ N) ∧
    Nonempty (N ⊗ divisorSheaf E ≅ (Scheme.Modules.pullback f).obj H) := by
  let P := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule X P := isInvertible_pullbackObj f H
  let ed := Stacks.Divisors.isInvertible_invertibleSheaf_picard E
  have p := DelPezzo.CubicPicard.pullbackClass_of_iso f H P iH inferInstance (Iso.refl _)
  constructor
  · have h : pointLineClass M + picardClass E = pointLineClass N := by
      rw [cm,cn,two_smul,← sub_sub,sub_add_cancel]
    exact (X.picardClass_eq_iff _ _ _ _).mp
      ((Stacks.SheafOfModules.picardClass_schemeTensor X M (divisorSheaf E) im ed).trans h)
  · have h : pointLineClass N + picardClass E = pointLineClass P := by
      rw [cn,sub_add_cancel]; exact p
    exact (X.picardClass_eq_iff _ _ _ _).mp
      ((Stacks.SheafOfModules.picardClass_schemeTensor X N (divisorSheaf E) iN ed).trans h)

theorem square_count (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [im : Stacks.Ample.IsInvertibleModule X M]
    (d : sections q (pointLineClass M) = 6)
    (e : sections q ((2 : ℤ) • pointLineClass M) = 20) :
    Module.finrank k (globalSectionsOverField k q M) = 6 ∧
    Module.finrank k (globalSectionsOverField k q (M ⊗ M)) = 20 := by
  let N : X.Modules := M ⊗ M
  letI : Stacks.Ample.IsInvertibleModule X N :=
    Stacks.SheafOfModules.isInvertible_schemeTensor X M M im im
  have h : pointLineClass N = (2 : ℤ) • pointLineClass M := by
    rw [two_smul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M im im
  have m : (Module.finrank k (globalSectionsOverField k q M) : ℤ) = 6 :=
    (sections_global q M inferInstance).symm.trans d
  have z : (Module.finrank k (globalSectionsOverField k q N) : ℤ) = 20 :=
    (sections_global q N inferInstance).symm.trans ((congrArg (sections q) h).trans e)
  change _ ∧ Module.finrank k (globalSectionsOverField k q N) = 20
  omega

theorem tangent_dimension [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (d : topologicalKrullDim X = 3) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (vol : cube q d (pointLineClass M) = 6)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsProper j]
    (face : j ≫ projToSpecCoeff k 5 = q) (pol : PanelG.RegularCut.cutTwist j 1 ≅ M) :
    topologicalKrullDim j.image = 3 := by
  let L : (AlgebraicGeometry.Proj (polyGrading k 5)).Modules := twistingSheaf (polyGrading k 5) 1
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 5)) L :=
    PanelG.RegularCut.cutBaseInvertible k 5 1
  letI := isInvertible_pullbackObj j L
  have h : selfIntersectionNumber k q (𝟙 X) 3 d.le ((Scheme.Modules.pullback j).obj L) = 6 :=
    (intersectionNumber_eq_of_forall_iso k q (𝟙 X) 3 d.le
      (fun _ => (Scheme.Modules.pullback j).obj L) (fun _ => M) (fun _ => ⟨pol⟩)).trans
      ((class_cube q d M).symm.trans vol)
  exact image_dimension q d (projToSpecCoeff k 5) j face L (h.trans_ne (by norm_num))


end FanoThreefolds.PanelE.GenusEightRecognition
