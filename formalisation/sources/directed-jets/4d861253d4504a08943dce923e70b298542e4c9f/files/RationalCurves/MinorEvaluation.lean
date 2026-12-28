import RationalCurves.MinorPolynomial
import RationalCurves.BlockPrimeTest

/-! Evaluate the scalar difference before pulling back to the test
scheme. Its vanishing in the fibre is membership in the prime. -/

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

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}
  {U A : C.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I J : Fin (size q) → Fin (N+1)) (v : Fin (N+1) → Γ(C,A))
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k (N+1)).left) {D : Z.Opens}
    (l : D ≤ (j ≫ (space L k (N+1)).hom) ⁻¹ᵁ A)

open Value

def pulledMinor : Γ((Scheme.Modules.pullback j).obj (twist L k (N+1) k.factorial),D) :=
  pullbackSectionsOn j _ _ _ l (evaluated h a q I J v)

theorem pulled_eq :
    pulledMinor h a q I J v j l =
      ((j ≫ (space L k (N+1)).hom).appLE A D l).hom (∏ t, v (J t)) • entry h a q I j l -
      ((j ≫ (space L k (N+1)).hom).appLE A D l).hom (∏ t, v (I t)) • entry h a q J j l := by
  have e : evaluated h a q I J v =
      ((space L k (N+1)).hom.app A).hom (∏ t, v (J t)) • value h a q I -
      ((space L k (N+1)).hom.app A).hom (∏ t, v (I t)) • value h a q J := by
    unfold evaluated comparison value
    rw [map_sub,Hom.app_smul,Hom.app_smul]
    rfl
  unfold pulledMinor entry
  rw [e,map_sub,pullbackSectionsOn_smul_native,pullbackSectionsOn_smul_native,
    Scheme.Hom.comp_appLE]
  rfl

theorem pulled_test (ha : IsAffineOpen A) (z : Z) (hz : z ∈ D) :
    ¬ zeroAt (pulledMinor h a q I J v j l) z hz ↔
      minor h a q I J v ∉ (prime j ha z (l hz)).asHomogeneousIdeal := by
  have hp := section_at_prime (algebra L k (N+1)) k.factorial ⟨A,ha⟩
    (comparison h a q I J v) (j z) (l hz)
    (some_degree k (N+1) h a ha (prime j ha z (l hz)))
  rw [of_comparison] at hp
  exact (not_congr (zeroAt_pull j (evaluated h a q I J v) z l hz)).trans hp

end Block
end
end RationalCurves.Ambient
