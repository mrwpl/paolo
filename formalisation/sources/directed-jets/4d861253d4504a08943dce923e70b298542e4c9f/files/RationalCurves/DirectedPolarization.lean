import RationalCurves.TwistProgression
import RationalCurves.JetNotGenerated

/-! Actual polarization on the integral closure of the free charts
and the integral line representing the rational twist. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Fibre
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {f : C ⟶ X}
  {n r k : ℕ} (P : d.Plot f n r k) [IsIntegral C] [NeZero k]

abbrev ampleOver := (Scheme.Modules.pullback P.ι).obj (d.polarization f k)

def power_iso (ℓ : ℕ) : tensorPow P.ampleOver ℓ ≅ P.twistY ℓ :=
  (pullbackTensorPowIso P.ι (d.polarization f k) ℓ).symm ≪≫
    (Scheme.Modules.pullback P.ι).mapIso (Ambient.powers (d.curveLine f) k (d.N+1) ℓ)

variable (B : C.Modules) (q z : ℕ)

abbrev twistLine := rationalLine P.π P.ampleOver B q z

theorem twistLine_isLine [B.IsLineBundle] : (P.twistLine B q z).IsLineBundle := by
  unfold twistLine rationalLine ampleOver
  infer_instance

def progression (w : ℕ) : adjusted P.π (P.twistY (w*q)) (moduleTensorPower B (w*z)) ≅
    tensorPow (P.twistLine B q z) w :=
  tensorCongrLeftIso (P.power_iso _).symm _ ≪≫ (powers P.π P.ampleOver B q z w).symm

end
end RationalCurves.Cone.Data.Plot
