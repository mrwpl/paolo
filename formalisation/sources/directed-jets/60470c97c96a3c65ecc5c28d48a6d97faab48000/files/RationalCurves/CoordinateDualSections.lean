import RationalCurves.AdaptedFrames

/-! A finite coframe of T produces the dual frame of the vector fields
on all subopens, for the geometric dual with its compatibility data. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules Module
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X : Scheme.{u}} {T : X.Modules} {U A : X.Opens} {r : ℕ}

namespace BundleFrame

variable (F : BundleFrame T U (Fin r))

def covector (a : Fin r) : Γ(dualSheaf T,U) :=
  (dualSheafSections T U).symm
    ⟨fun W => (F.basis _ W.hom.le).coord a, by
      intro B C f v
      exact F.coordinates C.hom.le f.left.le v a⟩

theorem coordinate (a : Fin r) (h : A ≤ U) (v : Γ(T,A)) :
    dualPair (F.covector a) h v = (F.basis A h).repr v a := rfl

theorem covector_duality (a b : Fin r) (h : A ≤ U) :
    dualPair (F.covector a) h (F.basis A h b) = if a = b then 1 else 0 := by
  rw [coordinate, Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

def pairing (v : Γ(T,U)) : Γ(dualSheaf T,U) →ₗ[Γ(X,U)] Γ(X,U) where
  toFun p := dualPair p le_rfl v
  map_add' p q := by rw [dualPair_add]
  map_smul' r p := by
    rw [dualPair_smul]
    change restriction (le_refl U) r * _ = r * _
    rw [ring_res_id]
    rfl

def pairingAt (h : A ≤ U) (v : Γ(T,A)) : Γ(dualSheaf T,U) →+ Γ(X,A) where
  toFun p := dualPair p h v
  map_zero' := rfl
  map_add' p q := by rw [dualPair_add]

theorem covector_expansion (p : Γ(dualSheaf T,U)) :
    ∑ a, dualPair p le_rfl (F.basis U le_rfl a) • F.covector a = p := by
  apply dualSheaf_ext
  intro A h
  refine (F.basis A h).ext (fun b => ?_)
  change pairingAt h (F.basis A h b) _ = _
  rw [map_sum]
  have ht (r : Γ(X,U)) (a : Fin _) :
      pairingAt h (F.basis A h b) (r • F.covector a) =
        restriction h r * (if a = b then 1 else 0) := by
    change dualPair (r • F.covector a) h (F.basis A h b) = _
    rw [dualPair_smul, F.covector_duality]
    rfl
  simp only [ht, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← F.compat le_rfl h b]
  exact (dualPair_res p h le_rfl _).symm

include F in
theorem represent (k : Γ(dualSheaf T,U) →ₗ[Γ(X,U)] Γ(X,U)) :
    ∃ v : Γ(T,U), ∀ p : Γ(dualSheaf T,U), dualPair p le_rfl v = k p := by
  refine ⟨∑ a, k (F.covector a) • F.basis U le_rfl a, fun p => ?_⟩
  conv => rhs; rw [← F.covector_expansion p]
  simp only [map_sum, _root_.map_smul, smul_eq_mul, mul_comm]

end BundleFrame
end
end RationalCurves
