import RationalCurves.JetAlgebra.ConeIdealPowers
import RationalCurves.JetAlgebra.CoherentDoubleFiltration

/-! The coherent double filtration specialised to the actual chosen-cone
high and radial coefficient maps. These are genuine coherent cokernels
inside fullJetAlgebra, with the manuscript's precise weight cutoff and
finite degree/rank sums. The affine quotient dictionary and line-generator
bound are not inferred from the existence of this filtration. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

instance fullHighSource_quasicoherent (k b : ℕ) :
    ∀ j, ((fullHighFamily X C f k b).source j).IsQuasicoherent :=
  fullHighFamily_source_quasicoherent X C f k b

instance fullRadialSource_quasicoherent (k b : ℕ) :
    ∀ j, ((fullRadialFamily X C f k b).source j).IsQuasicoherent :=
  fullRadialFamily_source_quasicoherent X C f k b

def fullCoherentDoubleFactor (k b p i m : ℕ) : C.toScheme.Modules :=
  (fullHighFamily X C f k b).coherentDoubleFactor (fullRadialFamily X C f k b) p i m

instance fullCoherentDoubleFactor_coherent (k b p i m : ℕ) :
    (fullCoherentDoubleFactor X C f k b p i m).IsCoherent :=
  HomogeneousFamily.coherentDoubleFactor_coherent _ _ p i m

theorem fullCoherentDoubleFactor_cutoff (k b p i m : ℕ) (h : m < p*(b+1)+i) :
    IsZero (fullCoherentDoubleFactor X C f k b p i m) := by
  exact (fullHighFamily X C f k b).coherentDoubleFactor_cutoff
    (fullRadialFamily X C f k b) (b+1) 1 (fun j => Nat.succ_le_of_lt j.2)
    (fun j => Nat.succ_le_succ (Nat.zero_le _)) p i m (by simpa only [Nat.mul_one] using h)

theorem fullJet_double_degree_sum (k b m : ℕ) :
    coherentDegree C ((fullJetAlgebra X C f k).part m) =
      ∑ p ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1),
        coherentDegree C (fullCoherentDoubleFactor X C f k b p i m) := by
  have hN : m < (m+1)*(b+1) := (Nat.lt_succ_self m).trans_le
    (by simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (m+1) (Nat.succ_le_succ (Nat.zero_le b)))
  exact coherent_double_degree_sum C (fullHighFamily X C f k b) (fullRadialFamily X C f k b)
    (b+1) (fun j => Nat.succ_le_of_lt j.2)
    (fun j => Nat.succ_le_succ (Nat.zero_le _)) (m+1) m hN

theorem fullJet_double_rank_sum (k b m : ℕ) :
    coherentRank ((fullJetAlgebra X C f k).part m) =
      ∑ p ∈ Finset.range (m+1), ∑ i ∈ Finset.range (m+1),
        coherentRank (fullCoherentDoubleFactor X C f k b p i m) := by
  have hN : m < (m+1)*(b+1) := (Nat.lt_succ_self m).trans_le
    (by simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (m+1) (Nat.succ_le_succ (Nat.zero_le b)))
  exact coherent_double_rank_sum C (fullHighFamily X C f k b) (fullRadialFamily X C f k b)
    (b+1) (fun j => Nat.succ_le_of_lt j.2)
    (fun j => Nat.succ_le_succ (Nat.zero_le _)) (m+1) m hN

end
end RationalCurves.JetAlgebra
