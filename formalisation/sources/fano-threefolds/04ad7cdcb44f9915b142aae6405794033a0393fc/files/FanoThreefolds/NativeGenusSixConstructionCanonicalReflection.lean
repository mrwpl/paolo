import FanoThreefolds.PanelEDoubleQuadricGeometry
import FanoThreefolds.PanelGRegularCutAdjunction
import FanoThreefolds.PanelBEmbeddingQuadrics

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelG.RegularCut (cutTwist cutTwistProduct cutTwistUnit cutTwistInvertible)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

@[instance_reducible] private noncomputable local instance canonicalReflectionMonoidal (Z : Scheme.{u}) :
    MonoidalCategory Z.Modules := Stacks.SheafOfModules.sheafTensorMonoidal Z.sheaf.obj Z.ringCatSheaf.2

attribute [local instance] cutTwistInvertible recognitionDivisorInvertible

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} {N : ℕ}
  (s : X ⟶ Spec (.of k)) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))

/-- Top cohomology reflected about the inverse hyperplane identifies the actual
third differential forms on a smooth polarized threefold. -/
theorem inverseHyperplane_of_reflection [proj : IsProjectiveVariety k s] [Smooth s]
    [IsProper s] [IsIntegral X] (d : topologicalKrullDim X = 3)
    (ample : Scheme.Modules.IsAmple X (cutTwist j 1))
    (reflectH : ∀ n : ℤ, Module.finrank k (cohomologyOverField k s (cutTwist j (-(n+1))) 3) =
      Module.finrank k (cohomologyOverField k s (cutTwist j n) 0)) :
    Nonempty (canonicalBundle s ≅ cutTwist j (-1)) := by
  classical
  let T := cutTwist j
  let H := T 1
  let w := canonicalBundle s
  let A : X.Modules := w ⊗ H
  letI : MMP.Mori.IsVariety k s := proj.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 d
  letI : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : Stacks.Ample.IsInvertibleModule X A := (Stacks.SheafOfModules.isInvertible_schemeTensor X w H
    (Stacks.RelativeVeryAmple.stacksIsInvertible X w) (Stacks.RelativeVeryAmple.stacksIsInvertible X H)).toAlgebraicGeometry
  let O : X.Modules := _root_.SheafOfModules.unit X.ringCatSheaf
  letI : Stacks.Ample.IsInvertibleModule X O :=
    (Stacks.SheafOfModules.isInvertible_unit X.presheaf X.ringCatIsSheaf).toAlgebraicGeometry
  let cancel (a : ℤ) : T a ⊗ T (-a) ≅ 𝟙_ X.Modules :=
    cutTwistProduct j a (-a) 0 (by omega) ≪≫ cutTwistUnit j
  let dual (a : ℤ) : T (-a) ≅ sheafDual (T a) :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 (T a) (T (-a)) (cancel a)
  have one : Module.finrank k (globalSectionsOverField k s A) = 1 := by
    rw [finrank_globalSectionsOverField]
    exact (recognitionSerreTopRank s d H (dual 1) (Iso.refl A)).symm.trans
      ((reflectH 0).trans ((finrank_cohomologyOverField_eq_of_iso k s (cutTwistUnit j) 0).trans
        (recognitionConstantRank s)))
  letI : Nontrivial (globalSectionsOverField k s A) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨z,hz⟩ := exists_ne (0 : globalSectionsOverField k s A)
  let t := Stacks.SheafOfModules.sectionsOfTop A z
  let φ : O ⟶ A := A.unitHomEquiv.symm t
  letI : Mono φ := isRegularSection_of_eval_top_ne_zero A t
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top A z).trans_ne hz)
  letI : IsIso φ := iso_lineMap_of_twist_ranks s H O A ample φ (by
    intro n E
    let a : ℤ := (n : ℤ) + 1
    let p : E ≅ T n := (PanelB.polynomialPullbackTwistPower j H (Iso.refl H) (n : ℤ)).symm
    let v : w ⊗ T a ≅ A ⊗ E := whiskerLeftIso w (cutTwistProduct j 1 n a (by dsimp [a]; omega)).symm ≪≫
      (α_ w H (T n)).symm ≪≫ whiskerLeftIso A p.symm
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
    exact (finrank_cohomologyOverField_eq_of_iso k s ((λ_ E) ≪≫ p) 0).trans
      ((reflectH n).symm.trans (recognitionSerreTopRank s d (T a) (dual a) v)))
  exact ⟨(ρ_ w).symm ≪≫ whiskerLeftIso w (cancel 1).symm ≪≫ (α_ w H (T (-1))).symm ≪≫
    whiskerRightIso (asIso φ).symm (T (-1)) ≪≫ λ_ (T (-1))⟩

/-- Dualizing the preceding isomorphism gives the original hyperplane itself. -/
noncomputable def anticanonical_of_inverseHyperplane (can : canonicalBundle s ≅ cutTwist j (-1)) :
    sheafDual (canonicalBundle s) ≅ cutTwist j 1 :=
  (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 _ _
    (whiskerRightIso can (cutTwist j 1) ≪≫ cutTwistProduct j (-1) 1 0 (by decide) ≪≫ cutTwistUnit j)).symm

end FanoThreefolds.PanelE.GenusSix.DirectionChart
