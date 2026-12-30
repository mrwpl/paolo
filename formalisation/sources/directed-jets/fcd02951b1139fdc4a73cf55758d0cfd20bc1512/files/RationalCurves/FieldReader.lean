import RationalCurves.SpecializeChart

/-! Read the tuple from the full ambient polynomial algebra.
Its cone and Pfaffian congruences follow from the exact chart kernel.
Every high coefficient maps to zero under the same character. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200
open Jets Ambient
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable {f : C ⟶ X}

namespace Plot
variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]

variable {Z : Scheme.{u}} (j : Z ⟶ P.total) (z : Z)
    (hz : (j ≫ P.π) z ∈ P.site.toOpens)
    (β : P.coordinates →+* K)
    (hv : ∀ a ∈ (P.atPoint j z hz).asHomogeneousIdeal, β (P.ambient a) = 0)

def readTuple := push β (k+1) ∘ raw k P.centreCoeffs

theorem read_entry (q : Fin k) (i : Fin (d.N+1)) :
    block (P.readTuple β) (q,i) = β (MvPolynomial.X (q,i)) := by
  rw [readTuple,block_push,block_raw]

include hv in
theorem valid_tuple :
    P.param.patch.satisfies ((P.coefficientMap β).comp (P.param.coeffs f P.inside))
      (P.readTuple β) := by
  apply (P.param.patch.test_iff _ _).mp
  let F := P.param.patch.family.base (P.param.coeffs f P.inside)
  apply (F.vanishing β).mp
  intro w hw
  have a := P.kernel_mem j z hz (P.ambient.symm w) ((P.equations _).mpr (by
    rw [RingEquiv.apply_symm_apply]
    exact hw))
  have eq := hv _ a
  rw [RingEquiv.apply_symm_apply] at eq
  exact eq

include hv in
theorem truncated (b : ℕ) (cut : Block.Cut (j ≫ P.ι) b)
    (q : Fin k) (hb : b < q.val + 1) (i : Fin (d.N+1)) :
    block (P.readTuple β) (q,i) = 0 := by
  have a := Block.high (j ≫ P.ι) b (P.param.frame f) P.inside P.site.2 z hz cut q hb i
  have e := hv _ a
  unfold ambient at e
  rw [local_generator] at e
  rw [read_entry]
  exact e

theorem minor_eq (q : Fin k) (I J : Fin (Block.size q) → Fin (d.N+1)) :
    β (P.ambient (P.test q I J)) =
      (∏ t, P.coefficientMap β (P.centreCoeffs (J t))) *
        (∏ t, block (P.readTuple β) (q,I t)) -
      (∏ t, P.coefficientMap β (P.centreCoeffs (I t))) *
        (∏ t, block (P.readTuple β) (q,J t)) := by
  simp only [test,Block.minor,Block.word,ambient,map_sub,map_mul,local_scalar,map_prod,
    local_generator,read_entry,coefficientMap,RingHom.comp_apply]

end Plot
end
end RationalCurves.Cone.Data
