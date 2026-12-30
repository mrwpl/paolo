import RationalCurves.DirectImageTorsion
import RationalCurves.DirectedProjectiveAtlas
import MiyaokaMori.AlgebraicGeometry.Modules.Flat.TorsionFreeOnCurveLocallyFree
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.Stacks01lc
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.Stacks01y1

/-! The sheaf S_m on the curve for multiples of k!. We use the actual
restriction of the ambient twist. We prove torsion
freeness unconditionally, separating the large-degree surjection needed
below from the local algebra on a smooth curve. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)

namespace Plot
variable {d f} {n r k : ℕ} (P : d.Plot f n r k)

variable [IsIntegral C] [NeZero k]

variable (ℓ : ℕ)

def twistY : P.total.Modules :=
  (Scheme.Modules.pullback P.ι).obj
    (Ambient.twist (d.curveLine f) k (d.N+1) (ℓ * k.factorial))

theorem twistY_line (hl : 0 < ℓ) : (P.twistY ℓ).IsLineBundle := by
  have := Ambient.twist_line_bundle (d.curveLine f) k (d.N+1)
    (ℓ * k.factorial) (dvd_mul_left _ _) (Nat.mul_pos hl (Nat.factorial_pos k))
  unfold twistY
  infer_instance

def sections : C.Modules := (pushforward P.π).obj (P.twistY ℓ)

theorem torsion_free (hl : 0 < ℓ) : (P.sections ℓ).IsTorsionFree := by
  letI := P.twistY_line ℓ hl
  exact DirectImage.line_push P.π (P.twistY ℓ)

theorem qc (hl : 0 < ℓ) : (P.sections ℓ).IsQuasicoherent := by
  letI := P.twistY_line ℓ hl
  letI := isQuasicoherent_of_isLocallyFree (P.twistY ℓ)
  exact isQuasicoherent_pushforward P.π (P.twistY ℓ)

theorem coherent_of_cover [IsLocallyNoetherian C] (hl : 0 < ℓ) {B : C.Modules}
    [B.IsCoherent] (q : B ⟶ P.sections ℓ) [Epi q] : (P.sections ℓ).IsCoherent := by
  letI := P.qc ℓ hl
  exact isCoherent_of_epi q

theorem free_of_cover [IsLocallyNoetherian C] (g : C ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (hC : topologicalKrullDim C ≤ 1) (hl : 0 < ℓ) {B : C.Modules} [B.IsCoherent]
    (q : B ⟶ P.sections ℓ) [Epi q] : (P.sections ℓ).IsLocallyFree := by
  letI := P.coherent_of_cover ℓ hl q
  apply isLocallyFree_of_free_stalk
  intro x
  obtain ⟨hdom,hpid⟩ := Smooth.stalk_isDomain_and_isPrincipalIdealRing_of_dim_le_one g hC x
  have : Module.Finite (C.presheaf.stalk x) ((P.sections ℓ).stalk x) :=
    finite_stalk_of_isCoherent _ x
  have : Module.IsTorsionFree (C.presheaf.stalk x) ((P.sections ℓ).stalk x) :=
    P.torsion_free ℓ hl x
  exact Module.free_of_finite_type_torsion_free'

end Plot
end
end RationalCurves.Cone.Data
