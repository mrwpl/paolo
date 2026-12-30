import RationalCurves.BlockEvaluation

/-! The homogeneous test on an affine base. The two seed products
are coefficients of degree zero. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Block

theorem ofPiece_sub {C : Scheme.{u}} (S : C.GradedQCAlgebra) (A : C.Opens) (m : ℕ)
    (a b : S.sectionsPiece A m) :
    S.ofPiece A m (a-b) = S.ofPiece A m a - S.ofPiece A m b :=
  map_sub (DirectSum.of (S.sectionsPiece A) m) a b

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}
  {U A : C.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I J : Fin (size q) → Fin (N+1)) (v : Fin (N+1) → Γ(C,A))

def minor :=
  (algebra L k (N+1)).sectionsUnitHom A (∏ t, v (J t)) * word h a q I -
  (algebra L k (N+1)).sectionsUnitHom A (∏ t, v (I t)) * word h a q J

def comparison : (algebra L k (N+1)).sectionsPiece A k.factorial :=
  (∏ t, v (J t)) • coeff h a q I - (∏ t, v (I t)) • coeff h a q J

theorem of_comparison :
    (algebra L k (N+1)).ofPiece A k.factorial (comparison h a q I J v) =
      minor h a q I J v := by
  unfold comparison minor
  rw [ofPiece_sub,← Scheme.GradedQCAlgebra.sectionsUnitHom_mul_ofPiece,
    ← Scheme.GradedQCAlgebra.sectionsUnitHom_mul_ofPiece,coeff_eq,coeff_eq]

def evaluated : Γ(twist L k (N+1) k.factorial,(space L k (N+1)).hom ⁻¹ᵁ A) :=
  (ProjectiveSections.compare (algebra L k (N+1)) k.factorial).app A
    (comparison h a q I J v)

end Block
end
end RationalCurves.Ambient
