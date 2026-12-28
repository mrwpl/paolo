import RationalCurves.TensorEntryComparison
import RationalCurves.TwistOnCurve

/-! For every weight above b the component line has negative degree,
hence each of its global tensor coordinates vanishes. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

open CurveDegree
namespace Block
variable {K : Type u} [Field K] (R : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
  (hd : topologicalKrullDim R.scheme ≤ 1)
  {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  (j : R.scheme ⟶ (space L k r).left)
  (q : Fin k)

theorem component_degree :
    deg R hd (line q j) =
      along R hd j (twist L k r k.factorial) +
        size q * along R hd (j ≫ (space L k r).hom) L := by
  change deg R hd (Scheme.Modules.tensor _ (tensorPow _ _)) = _
  rw [CurveDegree.add,CurveDegree.pow]

theorem smaller (H A : ℤ) (b : ℕ) (h : b * H + k.factorial * A < 0)
    (hn : H < 0) (hb : b < q.val + 1) : H + size q * A < 0 := by
  have hs : (size q : ℤ) * (q.val + 1 : ℤ) = k.factorial := by exact_mod_cast size_mul q
  have hb' : (b : ℤ) < q.val + 1 := by exact_mod_cast hb
  have hh : ((q.val : ℤ) + 1) * (H + size q * A) < 0 := by
    rw [mul_add,← mul_assoc _ (size q : ℤ),mul_comm _ (size q : ℤ),hs]
    exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_neg_right hb' hn) le_rfl).trans h
  exact neg_of_mul_neg_right hh (by positivity)

theorem cutoff (b : ℕ)
    (h : b * along R hd j (twist L k r k.factorial) +
      k.factorial * along R hd (j ≫ (space L k r).hom) L < 0)
    (hn : along R hd j (twist L k r k.factorial) < 0)
    (hb : b < q.val + 1) (I : Fin (size q) → Fin r) : component q I j = 0 := by
  by_contra he
  have hv := nonnegative R hd _ _ he
  rw [component_degree] at hv
  exact (smaller q _ _ b h hn hb).not_ge hv

end Block
end
end RationalCurves.Ambient
