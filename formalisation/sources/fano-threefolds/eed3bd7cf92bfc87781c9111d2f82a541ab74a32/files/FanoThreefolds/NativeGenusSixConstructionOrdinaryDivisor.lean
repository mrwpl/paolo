import FanoThreefolds.PanelBGrassmannianPicardAdjunction
import FanoThreefolds.PanelGRegularCutEquations
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
import StacksFrontier.RingTheory.Regular.AscentAlongRegularRingHom

open AlgebraicGeometry CategoryTheory Opposite
open FanoThreefolds.PanelB FanoThreefolds.PanelG.RegularCut
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k]

noncomputable abbrev quadricDivisor (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2) :=
  cutIdeal (prefixIdeal c 2).subschemeι ⟨2,Q⟩

noncomputable abbrev divisorEmbedding (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2) :=
  (quadricDivisor c Q).subschemeι ≫ (prefixIdeal c 2).subschemeι

theorem quadric_divisor_iso {X : Scheme.{u}}
    (v : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion v]
    (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2)
    (image : v.ker = prefixIdeal c 2 ⊔ formIdeal k 2 Q) :
    ∃ e : X ≅ (quadricDivisor c Q).subscheme, e.hom ≫ divisorEmbedding c Q = v := by
  let i := (prefixIdeal c 2).subschemeι
  let b := divisorEmbedding c Q
  letI : IsClosedImmersion b :=
    inferInstanceAs (IsClosedImmersion ((quadricDivisor c Q).subschemeι ≫ i))
  have eq : b.ker = v.ker := by
    change ((cutIdeal i ⟨2,Q⟩).subschemeι ≫ i).ker = _
    rw [cutIdeal_comp_ker, (prefixIdeal c 2).ker_subschemeι, image] <;> rfl
  let f := IsClosedImmersion.lift b v eq.le
  letI : IsIso f := IsClosedImmersion.isIso_lift b v eq
  exact ⟨asIso f, IsClosedImmersion.lift_fac b v eq.le⟩

variable [IsAlgClosed k] [CharZero k]

theorem quadric_regular (c : Fin 3 × Fin 10 → k) (good : IsSmoothExpectedSection k c)
    (Q : polyGrading k 9 2) (dim : topologicalKrullDim (quadricDivisor c Q).subscheme = 3) :
    IsRegularSection _ _ (cutSection (prefixIdeal c 2).subschemeι ⟨2,Q⟩) := by
  let P := (prefixIdeal c 2).subscheme
  let i := (prefixIdeal c 2).subschemeι
  let D := quadricDivisor c Q
  letI := prefixIntegral c good 2
  apply isRegularSection_of_eval_top_ne_zero
  intro zero
  have bot : D = ⊥ := by
    change zeroScheme P (cutTwist i 2) ((cutSection i ⟨2,Q⟩).eval (op ⊤)) = ⊥
    exact (congrArg (zeroScheme P (cutTwist i 2)) zero).trans
      (AlgebraicGeometry.zeroScheme_zero (X := P) (cutTwist i 2))
  letI : IsIso D.subschemeι := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (D.ker_subschemeι.trans bot)
  have different : (3 : WithBot ℕ∞) = 4 := dim.symm.trans
    ((IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (asIso D.subschemeι)).isHomeomorph).trans
      (prefixNet_topologicalKrullDim c good 2))
  exact (by decide : (3 : WithBot ℕ∞) ≠ 4) different

theorem quadric_ample (c : Fin 3 × Fin 10 → k) :
    Scheme.Modules.IsAmple (prefixIdeal c 2).subscheme (sectionTwist (prefixIdeal c 2).subschemeι 2) :=
  (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (sectionTwist_positiveAmple (prefixIdeal c 2).subschemeι 2 (by decide))

/-- The actual degree-two Cartier divisor is connected by ampleness and
the depth bound at the closed points of the smooth fourfold. -/
theorem quadric_connected (c : Fin 3 × Fin 10 → k) (good : IsSmoothExpectedSection k c)
    (Q : polyGrading k 9 2) (dim : topologicalKrullDim (quadricDivisor c Q).subscheme = 3) :
    ConnectedSpace (quadricDivisor c Q).subscheme := by
  let P := (prefixIdeal c 2).subscheme
  let i := (prefixIdeal c 2).subschemeι
  let p := prefixStructure c 2
  letI := prefixIntegral c good 2
  letI : IsProper p := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k 9))
  letI : SmoothOfRelativeDimension 4 p := prefixNet_smoothOfRelativeDimension c good 2
  letI := SmoothOfRelativeDimension.smooth 4 p
  have depth (x : P) (hx : IsClosed ({x} : Set P)) :
      (2 : ℕ∞) ≤ Module.depth (P.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (P.presheaf.stalk x) := by
    letI := isRegularLocalRing_stalk_of_smooth_over_field p x
    have eqn := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      (P.presheaf.stalk x)).2
    change ((Module.depth (P.presheaf.stalk x) (IsLocalRing.maximalIdeal _) (P.presheaf.stalk x) : ℕ∞) :
      WithBot ℕ∞) = _ at eqn
    apply WithBot.coe_le_coe.mp
    rw [eqn, ← topologicalKrullDimAt_eq_krullDimOfRing_stalk k P p x hx,
      topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field 4 p]
    exact WithBot.coe_le_coe.mpr (by decide : (2 : ℕ∞) ≤ 4)
  exact Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple k p (cutTwist i 2)
    (inst := cutTwistInvertible i 2) (quadric_ample c) (cutSection i ⟨2,Q⟩)
    (quadric_regular c good Q dim) depth

end FanoThreefolds.PanelE.GenusSix.Ordinary
