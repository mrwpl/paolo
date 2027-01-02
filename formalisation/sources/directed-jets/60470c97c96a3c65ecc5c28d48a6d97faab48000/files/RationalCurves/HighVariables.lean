import RationalCurves.BlockPrimeTest
import RationalCurves.BlockDegreeCut

/-! Pointwise coefficient cutoff. A homogeneous prime containing a
pure coordinate power contains the coordinate itself, without any
separability condition on the power. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

namespace Block
variable {C Z : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  (j : Z ⟶ (space L k r).left) (b : ℕ)

def Cut : Prop :=
  ∀ q : Fin k, b < q.val + 1 → ∀ I : Fin (size q) → Fin r, component q I j = 0

variable {U A : C.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U)
    (ha : IsAffineOpen A) (z : Z) (hz : (j ≫ (space L k r).hom) z ∈ A)

theorem high (cut : Cut j b) (q : Fin k) (hb : b < q.val + 1) (i : Fin r) :
    variableSection k r h a q i ∈ (prime j ha z hz).asHomogeneousIdeal := by
  let p := prime j ha z hz
  apply p.isPrime.mem_of_pow_mem (size q)
  rw [← pure_word]
  by_contra hv
  have hn := (component_prime h a q (fun _ => i) j ha z hz).mpr hv
  apply hn
  rw [cut q hb]
  change (line q j).presheaf.germ ⊤ z trivial (0 : Γ(line q j,⊤)) ∈ _
  rw [map_zero]
  exact Submodule.zero_mem _

end Block
end
end RationalCurves.Ambient
