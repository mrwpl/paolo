import RationalCurves.AmbientPolarization
import RationalCurves.CoordinateSections

/-! Ordered tensor coordinates of a whole weight block, in degree k!.
All indices are retained, including mixed products. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

namespace Block
section
variable {k : ℕ} (q : Fin k)

def size := k.factorial / (q.val+1)

theorem size_mul : size q * (q.val+1) = k.factorial :=
  Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos _) q.isLt)

theorem positive : 0 < size q := by
  have e := size_mul q
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, zero_mul] at e
  exact (Nat.factorial_pos k).ne e

end

section
variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (size q) → Fin r)

def word : (algebra L k r).sectionsRing A :=
  ∏ t, variableSection k r h a q (I t)

theorem weight : word h a q I ∈ (algebra L k r).sectionsGrading A k.factorial := by
  have he : (∑ _t : Fin (size q), (q.val+1)) = k.factorial := by
    simpa [Finset.sum_const] using size_mul q
  rw [← he]
  exact SetLike.prod_mem_graded ((algebra L k r).sectionsGrading A) (fun _ => q.val+1)
    (fun t => variableSection k r h a q (I t)) (fun _ _ => ⟨_,rfl⟩)

def coeff : Γ((algebra L k r).part k.factorial,A) := (weight h a q I).choose

theorem coeff_eq : (algebra L k r).ofPiece A k.factorial (coeff h a q I) = word h a q I :=
  (weight h a q I).choose_spec

theorem local_word (ha : IsAffineOpen A) :
    localPoly k r h a ha (word h a q I) =
      ∏ t, MvPolynomial.X (q,I t) := by
  simp only [word,map_prod,local_generator]

theorem pure_word (j : Fin r) :
    word h a q (fun _ => j) = variableSection k r h a q j ^ size q := by
  simp [word]

end
end Block
end
end RationalCurves.Ambient
