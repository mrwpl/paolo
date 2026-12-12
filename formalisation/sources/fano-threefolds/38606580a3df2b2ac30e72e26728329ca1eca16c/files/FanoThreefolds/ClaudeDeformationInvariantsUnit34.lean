import FanoThreefolds.ClaudeDeformationInvariantsUnit33
import FanoThreefolds.PanelBRestartBoundCombined

/-!
# Unit34: the Picard number of a Fano threefold is the rank of its integral Picard group

For a smooth projective threefold `X` over an algebraically closed field of characteristic zero
with ample anticanonical sheaf, the numerical Picard number `ρ(X) = dim_ℝ N₁(X)` equals
`rank_ℤ Pic(X)` (as an element of `ℕ∞`).  This combines

* the linear algebra of Unit33 (`toENat_rank_quot_eq₃₃`), applied to the actual curve degree
  homomorphisms `curvePicardDegree s C : Pic(X) →+ ℤ`, and
* the accepted universe-polymorphic theorem
  `FanoThreefolds.PanelB.DegreeBound.fano_picard_numerical_kernel` (numerically trivial Picard
  classes of a Fano threefold are trivial).
-/

open AlgebraicGeometry CategoryTheory
open MMP.Mori (ProperCurve OneCycle NumericalCurveClasses)

universe u

namespace FanoThreefolds.PanelF.Claude20261208

section Bridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]

/-- The family of actual integral curve-degree homomorphisms on `Pic(X)`. -/
noncomputable abbrev curveDeg₃₄ : ProperCurve s → X.picardGroup →+ ℤ :=
  fun C => PanelB.DegreeBound.curvePicardDegree s C

theorem degForm₃₃_picardClass₃₄ (L : X.Modules) [l : Stacks.Ample.IsInvertibleModule X L] :
    degForm₃₃ (curveDeg₃₄ s) (X.picardClass L l) = OneCycle.degree ℝ s L := by
  unfold degForm₃₃ OneCycle.degree
  congr 1
  funext C
  rw [curveDeg₃₄, PanelB.DegreeBound.curvePicardDegree_class]

theorem mem_numericallyTrivial_iff₃₄ (z : OneCycle ℝ s) :
    z ∈ OneCycle.numericallyTrivial s ↔
      ∀ g : X.picardGroup, degForm₃₃ (curveDeg₃₄ s) g z = 0 := by
  rw [OneCycle.mem_numericallyTrivial]
  constructor
  · intro h g
    obtain ⟨L, hL, rfl⟩ :=
      Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf g
    letI inv : Stacks.Ample.IsInvertibleModule X L :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL
    have e := degForm₃₃_picardClass₃₄ s L
    have h' := h L
    exact (LinearMap.congr_fun e z).trans h'
  · intro h L _
    have e := degForm₃₃_picardClass₃₄ s L
    rw [← e]
    exact h _

end Bridge

section Fano

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [hX : IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3)
    [anti : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (amp : Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)))

include hd amp in
/-- **The Picard number of a Fano threefold is the integral rank of its Picard group.** -/
theorem picardNumber_eq_rank₃₄ :
    MMP.Mori.picardNumber s = (Module.rank ℤ X.picardGroup).toENat := by
  unfold MMP.Mori.picardNumber
  exact toENat_rank_quot_eq₃₃ (curveDeg₃₄ s) (OneCycle.numericallyTrivial s)
    (fun g hg => PanelB.DegreeBound.fano_picard_numerical_kernel s hd amp g hg)
    (mem_numericallyTrivial_iff₃₄ s)

end Fano

end FanoThreefolds.PanelF.Claude20261208
