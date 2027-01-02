import RationalCurves.RadialSheafSequence

/-! Lifted frames over arbitrary subopens of a trivializing open. -/

open AlgebraicGeometry CategoryTheory Module
universe u
namespace RationalCurves.Radial.Sequence
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {E V : X.Modules} {A B U U' : X.Opens} {d : ℕ}
  {S : Sequence E V}

namespace Chart
variable (c : S.Chart U d)

theorem proj_up (a : A ≤ U) (j : Fin d) :
    S.proj A (E.res a (c.up j)) = c.frame.basis _ a j := by
  change S.p.app A (E.res a (c.up j)) = _
  rw [Pfaffian.res_apply]
  change V.res a (S.proj _ _) = _
  rw [c.down, c.frame.compat]

def restrict (a : A ≤ U) : S.Chart A d where
  frame := c.frame.restrict a
  up j := E.res a (c.up j)
  down := c.proj_up a

def rows (a : A ≤ U) : Lifts (S.inc A) (S.proj A) (c.frame.basis _ a) where
  v := Fin.cons (S.inc A 1) (fun j => E.res a (c.up j))
  zero := rfl
  succ j := by simpa using c.proj_up a j

def total : BundleFrame E U (Fin (d+1)) where
  basis A a := (c.rows a).frame (S.injective A) (S.exact_sections A)
  compat := by
    intro A B a h j
    simp only [Lifts.frame, Basis.mk_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Lifts.zero, S.radial_res, Lifts.zero]
    · simp only [rows, Fin.cons_succ, E.res_res]

theorem total_first (a : A ≤ U) : c.total.basis _ a 0 = S.inc A 1 :=
  (c.rows a).frame_zero (S.injective A) (S.exact_sections A)

theorem total_project (a : A ≤ U) (j : Fin d) :
    S.proj A (c.total.basis _ a j.succ) = c.frame.basis _ a j :=
  (c.rows a).frame_succ (S.injective A) (S.exact_sections A) j

theorem total_det (c' : S.Chart U' d) (a : A ≤ U) (b : A ≤ U') :
    ((c.total.basis _ a).toMatrix (c'.total.basis _ b)).det =
      ((c.frame.basis _ a).toMatrix (c'.frame.basis _ b)).det :=
  (c.rows a).det (c'.rows b) (S.injective A) (S.exact_sections A)

end Chart

theorem rank (S : Sequence E V) (h : BundleRank V d) : BundleRank E (d+1) := by
  intro x
  obtain ⟨U,hU,⟨c⟩⟩ := S.cover h x
  exact ⟨U,hU,⟨c.total⟩⟩

end
end RationalCurves.Radial.Sequence
