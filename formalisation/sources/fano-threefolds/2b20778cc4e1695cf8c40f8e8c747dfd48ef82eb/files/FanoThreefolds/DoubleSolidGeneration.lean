import FanoThreefolds.DoubleSolidGenerationFixed
import FanoThreefolds.DoubleSolidGenerationCurve
import FanoThreefolds.QuadricsRegularCurve

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance solidGenerationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The complete system of the original polarization generates every stalk on the threefold. -/
theorem doubleSolidGlobalGeneration {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2) :
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have rank := doubleSolidSectionCount s hd H ample square cube
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a : Γ(H, ⊤))
  have reg := isRegularSection_of_eval_top_ne_zero H t
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne ha)
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have eD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  obtain ⟨b, _, rz⟩ := fixedCartier_regularSection s hd H ⟨a,ha⟩
    (doubleSolidNoFixedDivisor s hd H ample square cube) D eD
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let N := (Scheme.Modules.pullback C.subschemeι).obj G
  let q := C.subschemeι ≫ D.subschemeι ≫ s
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj C.subschemeι G
  have ampleG := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion D.subschemeι H ample
  have ampleN := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion C.subschemeι G ampleG
  obtain ⟨d, constants, genusOne, degree⟩ := quadricsRegularSectionCurve s hd H ample square t reg z rz
  rw [cube] at degree
  change invertibleCurveDegree k q d.le N = 2 at degree
  have generated := genusOne_generates_of_two_le_degree q d constants genusOne
    (regularPairDualizingTrivial s hd H square t reg z rz) N ampleN degree.ge
  have both := (quadricsRegularPairRestriction s hd H ample square t reg z rz).1
  have first := (restriction_to_regular_member s H t reg (recognitionConstantRank s)
    (recognitionStructureCohomology s hd H ample square 1 (by decide))).1
  exact recognitionGenerates_of_member H _ first (recognitionGenerates_of_member G _ both.of_comp generated)

end FanoThreefolds
