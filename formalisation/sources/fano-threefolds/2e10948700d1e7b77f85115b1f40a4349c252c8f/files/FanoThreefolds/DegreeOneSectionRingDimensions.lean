import FanoThreefolds.DegreeOneSectionRingCohomology

/-!
UNCOMPILED supporting Cartier section-dimension adapter. The exact-sequence
construction is narrowly adapted from the accepted private cutPowerSequence in
FanoThreefolds/RecognitionSectionsCurve.lean; all source hashes are recorded.
The coefficient field, line bundle and actual zero scheme are unchanged.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleAddIso)
universe u

namespace FanoThreefolds.DegreeOneResume

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance sectionDimensionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

theorem regularPowerCutSequence {X : Scheme.{u}} (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) (n : ℤ) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    ∃ (f : tensorPowModule X H (n - 1) ⟶ tensorPowModule X H n)
      (g : tensorPowModule X H n ⟶ (Scheme.Modules.pushforward i).obj (tensorPowModule D.subscheme G n))
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let P := tensorPowModule X H
  obtain ⟨w, hseq⟩ := shortExact_zeroScheme_twist_of_isRegularSection X H t reg (P (n - 1))
  let S := ShortComplex.mk _ _ w
  let e : (P (n - 1) ⊗ H : X.Modules) ≅ P n :=
    whiskerLeftIso _ (tensorPowModuleOneIso X H).symm ≪≫ tensorPowModuleAddIso X H (n - 1) 1 ≪≫
      eqToIso (congrArg P (sub_add_cancel n 1))
  let b := (Scheme.Modules.pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso e ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso i H n)
  let f : P (n - 1) ⟶ P n := S.f ≫ e.hom
  let g : P n ⟶ (Scheme.Modules.pushforward i).obj (tensorPowModule D.subscheme G n) := e.inv ≫ S.g ≫ b.hom
  have w' : f ≫ g = 0 := by
    change (S.f ≫ e.hom) ≫ e.inv ≫ S.g ≫ b.hom = 0
    rw [Category.assoc, e.hom_inv_id_assoc, ← Category.assoc, S.zero, Limits.zero_comp]
  refine ⟨f, g, w', ShortComplex.shortExact_of_iso (S₁ := S) ?_ hseq⟩
  exact ShortComplex.isoMk (Iso.refl _) e b (by simp [f]) (by simp [g])

/-- The exact section-dimension recurrence for every supplied regular cut
and every integer twist whose preceding H¹ vanishes. -/
theorem regularPowerSectionDimension {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) (n : ℤ)
    (van : Subsingleton (cohomologyOverField k s (tensorPowModule X H (n-1)) 1)) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    Module.finrank k (cohomologyOverField k s (tensorPowModule X H n) 0) =
      Module.finrank k (cohomologyOverField k s (tensorPowModule X H (n-1)) 0) +
      Module.finrank k (cohomologyOverField k (i ≫ s) (tensorPowModule D.subscheme G n) 0) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let A := tensorPowModule X H (n-1)
  let B := tensorPowModule X H n
  let C := tensorPowModule D.subscheme G n
  letI : A.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s A
  letI : B.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s B
  letI := finiteDimensional_cohomologyOverField_of_isProper k s A 0
  letI := finiteDimensional_cohomologyOverField_of_isProper k s B 0
  obtain ⟨f,g,w,seq⟩ := regularPowerCutSequence H t reg n
  obtain ⟨δ,inj,exact₁,exact₂,_⟩ := exists_cohomologyOverField_longExactSequence k s seq
  let f₀ := (cohomologyOverFieldMap k s f 0).hom
  let g₀ := (cohomologyOverFieldMap k s g 0).hom
  have onto : Function.Surjective g₀ := fun y => (exact₂ 0 y).mp (van.elim _ _)
  have ker : LinearMap.ker g₀ = LinearMap.range f₀ := LinearMap.exact_iff.mp (exact₁ 0)
  have dim := g₀.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,ker,
    LinearMap.finrank_range_of_inj inj] at dim
  have compare := finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i s C 0
  change Module.finrank k (cohomologyOverField k s B 0) =
    Module.finrank k (cohomologyOverField k s A 0) +
    Module.finrank k (cohomologyOverField k (i ≫ s) C 0)
  rw [compare]
  exact dim.symm.trans (Nat.add_comm _ _)

end FanoThreefolds.DegreeOneResume
