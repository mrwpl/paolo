import FanoThreefolds.RecognitionSectionsCurve
import FanoThreefolds.RecognitionGeometryLadder
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoGeneration

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.ProjectiveFromSections (GeneratesStalks)
universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- Generation of the restricted polarization on one zero scheme gives generation on
the ambient scheme if all the restricted sections lift. -/
theorem recognitionGenerates_of_member {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (t : Γ(H, ⊤)) :
    let D := zeroScheme X H t
    let L := (Scheme.Modules.pullback D.subschemeι).obj H
    Function.Surjective (pullbackGlobalSections D.subschemeι H) →
    GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) →
    GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  intro D L lifts generates
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property H :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X H)
  apply generatesStalks_of_forall_exists_mem_nonvanishingLocus
  intro x
  by_cases hx : x ∈ D.supportSet
  · obtain ⟨y, rfl⟩ : x ∈ Set.range D.subschemeι := by
      rw [D.range_subschemeι]
      exact hx
    obtain ⟨a, ha⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks
      (id : Γ(L, ⊤) → Γ(L, ⊤)) generates y
    obtain ⟨b, rfl⟩ := lifts a
    refine ⟨b, ?_⟩
    change y ∈ Stacks.NonvanishingOpen.nonvanishingOpen _ L (pullbackGlobalSections D.subschemeι H b) at ha
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections] at ha
    exact ha
  · exact ⟨t, (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H t x).mpr hx⟩

@[instance_reducible] noncomputable local instance recognitionGenerationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- For an intrinsic cubic polarization, generation on one nonzero member suffices.
The needed lifting of sections is a consequence of the intrinsic hypotheses. -/
theorem recognitionGenerates_of_fundamentalMember {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let L := (Scheme.Modules.pullback D.subschemeι).obj H
    GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) → GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) :=
  recognitionGenerates_of_member H _ (recognitionFundamentalMemberRestriction s hd H ample square cube t ht).2.2.1

/-- A single integral regular two-section intersection suffices for global generation
of the original polarization. Its dimension, genus, degree and restriction maps follow
from the intrinsic hypotheses. -/
theorem recognitionGenerates_of_integralRegularPair {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2 z →
      IsIntegral (zeroScheme D.subscheme G (z.eval (op ⊤))).subscheme →
      GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  intro D G z reg hC
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let q := C.subschemeι ≫ D.subschemeι ≫ s
  let L := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : IsIntegral C.subscheme := hC
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  have first := recognitionFundamentalMemberRestriction s hd H ample square cube t ht
  have both := recognitionFundamentalIntersectionRestriction s hd H ample square cube t ht z reg
  obtain ⟨dimC, constants, _, gen, deg⟩ := recognitionRegularSectionCurve s hd H ample square cube t first.1 z reg
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop) :=
    isIso_globalSections_of_finrank_eq_one q (finrank_globalSections_eq_one k q)
  let context : CohenMacaulayCurveSituation.{u} :=
    { k := k, X := C.subscheme, f := q, dimension_one := dimC }
  have sep : SurjectsOnDegreeTwo q L := context.surjectsOnDegreeTwo_of_two_mul_genus_add_one_le L (by
    change 2 * (genus q : ℤ) + 1 ≤ invertibleCurveDegree k q dimC.le L
    change genus q = 1 at gen
    change invertibleCurveDegree k q dimC.le L = 3 at deg
    rw [gen, deg]
    decide)
  exact recognitionGenerates_of_member H _ first.2.2.1
    (recognitionGenerates_of_member G _ both.2.1.of_comp
      (generatesStalks_id_of_surjectsOnDegreeTwo q L sep))

end FanoThreefolds
