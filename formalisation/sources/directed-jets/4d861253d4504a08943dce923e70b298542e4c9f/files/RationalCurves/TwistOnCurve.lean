import RationalCurves.LargeAmpleTwist
import RationalCurves.SlopeConvexity
import RationalCurves.LineInjectionDegree

/-! Degrees on actual integral test curves, including singular ones.
Only the nonnegativity of the large ample twist is needed to extract
the strict inequalities for the smaller one. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.CurveDegree
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] (C : AlgebraicGeometry.Proj.SchemeOver K)
  [IsIntegral C.scheme] [IsNoetherian C.scheme] [IsProper C.toBase]
  (hC : topologicalKrullDim C.scheme ≤ 1)

theorem pow (M : C.scheme.Modules) [M.IsLineBundle] (n : ℕ) :
    deg C hC (tensorPow M n) = (n : ℤ)*deg C hC M :=
  (congr C hC _ _ (Fibre.powerRight M n).symm).trans (power C hC M n)

theorem ample (M : C.scheme.Modules) [M.IsLineBundle] (h : IsAmple M) :
    0 ≤ deg C hC M := by
  obtain ⟨n,hn,s,hs,_⟩ := h.2 (genericPoint C.scheme)
  have he : s ≠ 0 := by
    intro e
    apply hs
    change (tensorPow M n).presheaf.germ ⊤ (genericPoint C.scheme) trivial s ∈ _
    rw [e,map_zero]
    exact Submodule.zero_mem _
  have hp := nonnegative C hC _ s he
  rw [pow] at hp
  by_contra! hm
  exact not_lt_of_ge hp (mul_neg_of_pos_of_neg (by exact_mod_cast hn) hm)

variable {X : Scheme.{u}} (j : C.scheme ⟶ X) (M N : X.Modules)
  [M.IsLineBundle] [N.IsLineBundle]

abbrev along := deg C hC ((Scheme.Modules.pullback j).obj M)

theorem along_tensor :
    along C hC j (Scheme.Modules.tensor M N) = along C hC j M + along C hC j N :=
  (congr C hC _ _ (pullbackTensorIso j M N)).trans (add C hC _ _)

theorem along_pow (n : ℕ) :
    along C hC j (tensorPow M n) = n*along C hC j M :=
  (congr C hC _ _ (pullbackTensorPowIso j M n)).trans (pow C hC _ n)

theorem along_ample [IsClosedImmersion j] (h : IsAmple M) :
    0 ≤ along C hC j M :=
  ample C hC _ (IsAmple.pullback_of_isClosedImmersion j M h)

theorem along_comp {Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules) [L.IsLineBundle] :
    along C hC j ((Scheme.Modules.pullback f).obj L) = along C hC (j ≫ f) L :=
  congr C hC _ _ ((pullbackComp j f).app L)

end
end RationalCurves.CurveDegree
