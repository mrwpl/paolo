import RationalCurves.ExteriorFrames

/-!
# Frames for a line kernel with its distinguished generator

Version 13, lines 204–212. No ambient splitting is needed. Lift a basis
of the quotient and put the given radial generator in the first slot.
-/

open Module Submodule
namespace RationalCurves.Radial
noncomputable section

variable {R E V : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup V] [Module R V] {d : ℕ} {i : R →ₗ[R] E} {p : E →ₗ[R] V}

structure Lifts (i : R →ₗ[R] E) (p : E →ₗ[R] V) (b : Basis (Fin d) R V) where
  v : Fin (d+1) → E
  zero : v 0 = i 1
  succ : ∀ j, p (v j.succ) = b j

variable {b : Basis (Fin d) R V}

def lifts (i : R →ₗ[R] E) (p : E →ₗ[R] V) (hp : Function.Surjective p)
    (b : Basis (Fin d) R V) : Lifts i p b where
  v := Fin.cons (i 1) (fun j => (hp (b j)).choose)
  zero := rfl
  succ j := by simpa using (hp (b j)).choose_spec

theorem Lifts.project_zero (a : Lifts i p b) (ex : Function.Exact i p) :
    p (a.v 0) = 0 := (ex _).mpr ⟨1, a.zero.symm⟩

theorem Lifts.independent (a : Lifts i p b) (hi : Function.Injective i) (ex : Function.Exact i p) :
    LinearIndependent R a.v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  have h := congrArg p hc
  simp only [map_add, map_smul, a.project_zero ex, smul_zero, zero_add, map_sum, a.succ,
    map_zero] at h
  have hs := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => c j.succ) h
  refine Fin.cases ?_ hs
  simp only [hs, zero_smul, Finset.sum_const_zero, add_zero, a.zero] at hc
  apply hi
  simpa using (show i (c 0 • (1 : R)) = 0 from (map_smul i _ _).trans hc)

theorem Lifts.span (a : Lifts i p b) (ex : Function.Exact i p) :
    ⊤ ≤ Submodule.span R (Set.range a.v) := by
  intro x _
  let y := ∑ j : Fin d, b.repr (p x) j • a.v j.succ
  have hy : p y = p x := by
    simp only [y, map_sum, map_smul, a.succ, Basis.sum_repr]
  obtain ⟨c, hc⟩ := (ex (x - y)).mp (by rw [map_sub, hy, sub_self])
  have hm (j : Fin (d+1)) : a.v j ∈ Submodule.span R (Set.range a.v) :=
    Submodule.subset_span (Set.mem_range_self j)
  have hx : c • a.v 0 + y = x := by
    rw [a.zero, ← map_smul, smul_eq_mul, mul_one, hc, sub_add_cancel]
  rw [← hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ c (hm 0))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hm j.succ))

def Lifts.frame (a : Lifts i p b) (hi : Function.Injective i) (ex : Function.Exact i p) :
    Basis (Fin (d+1)) R E :=
  Basis.mk (a.independent hi ex) (a.span ex)

theorem Lifts.frame_zero (a : Lifts i p b) (hi : Function.Injective i) (ex : Function.Exact i p) :
    a.frame hi ex 0 = i 1 := by rw [frame, Basis.mk_apply, a.zero]

theorem Lifts.frame_succ (a : Lifts i p b) (hi : Function.Injective i) (ex : Function.Exact i p)
    (j : Fin d) : p (a.frame hi ex j.succ) = b j := by rw [frame, Basis.mk_apply, a.succ]

theorem Lifts.frame_coord (a : Lifts i p b) (hi : Function.Injective i)
    (ex : Function.Exact i p) (j : Fin d) (v : E) :
    (a.frame hi ex).repr v j.succ = b.repr (p v) j := by
  have h : (a.frame hi ex).coord j.succ = (b.coord j).comp p := by
    apply (a.frame hi ex).ext
    refine Fin.cases ?_ (fun l => ?_)
    · rw [LinearMap.comp_apply, show p (a.frame hi ex 0) = 0 from by rw [frame, Basis.mk_apply, a.project_zero ex]]
      simp [Basis.coord_apply]
    · rw [LinearMap.comp_apply, a.frame_succ]
      simp [Basis.coord_apply, Finsupp.single_apply]
  exact LinearMap.congr_fun h v

end
end RationalCurves.Radial
