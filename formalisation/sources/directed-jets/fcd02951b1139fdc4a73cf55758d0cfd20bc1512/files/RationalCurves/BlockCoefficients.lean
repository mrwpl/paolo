import RationalCurves.BlockWords

/-! The degree-k! coefficient in the actual sheaf of graded pieces
restricts and changes by the inverse power of the line frame. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

namespace Block
variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (size q) → Fin r)

theorem coeff_res (t : B ≤ A) :
    ((algebra L k r).part k.factorial).res t (coeff h a q I) =
      coeff h (t.trans a) q I := by
  apply (algebra L k r).ofPiece_injective B k.factorial
  have he := congrArg ((algebra L k r).sectionsRestrictHom t) (coeff_eq h a q I)
  rw [Scheme.GradedQCAlgebra.sectionsRestrictHom_ofPiece] at he
  exact he.trans (by simp only [coeff_eq,word,map_prod,variableSection_res])

theorem coeff_change (g : IsFrame L V y) (b : A ≤ V) (z : Γ(C,A))
    (e : L.res a x = z • L.res b y) :
    coeff g b q I = (z ^ size q) • coeff h a q I := by
  apply (algebra L k r).ofPiece_injective A k.factorial
  rw [← Scheme.GradedQCAlgebra.sectionsUnitHom_mul_ofPiece,coeff_eq,coeff_eq]
  unfold word
  simp_rw [variableSection_change k r h a g b z e q]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,map_pow]

end Block
end
end RationalCurves.Ambient
