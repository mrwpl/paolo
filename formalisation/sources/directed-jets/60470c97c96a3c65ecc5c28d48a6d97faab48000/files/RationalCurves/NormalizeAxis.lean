import RationalCurves.SeedSeparation
import RationalCurves.GlueComparisons
import RationalCurves.RegularRank

/-! Normalize the radial inclusion by one global unit on the regular
open, constructed from compatible local multipliers. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}


namespace Data
variable {U : X.Opens} {A B : U.toScheme.Opens} (h : U ≤ Pfaffian.splitOpen i r)

def adapted := sequenceOver d.equations i
  (Pfaffian.pulledRank (i := i) (r := r) U.ι (fun x => h x.property))

structure AxisOpen (n : ℕ) (A : U.toScheme.Opens) where
  P : d.Chart n r
  nonempty : ∃ x, x ∈ P.c.base
  inside : A ≤ U.ι ⁻¹ᵁ P.c.base
  D : (d.adapted h).Chart A r

variable {d h}

def AxisOpen.restrict (Z : d.AxisOpen h n A) (a : B ≤ A) : d.AxisOpen h n B :=
  ⟨Z.P,Z.nonempty,a.trans Z.inside,Z.D.restrict a⟩

variable (d h) (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
  [Smooth (π₁ d.equations)] (hc : CharZero K ∨ IsIso i)

theorem axis_cover (x : U.toScheme) :
    ∃ A : U.toScheme.Opens, x ∈ A ∧ Nonempty (d.AxisOpen h n A) := by
  obtain ⟨P,hx⟩ := d.cover n (h x.property)
  obtain ⟨W,hw,⟨D⟩⟩ := (d.adapted h).cover
    (Pfaffian.pulledRank (i := i) (r := r) U.ι (fun y => h y.property)) x
  exact ⟨(U.ι ⁻¹ᵁ P.c.base) ⊓ W, ⟨hx,hw⟩, ⟨⟨P,⟨_,hx⟩,inf_le_left,D.restrict inf_le_right⟩⟩⟩

def axisTriv (z : Nonempty (d.AxisOpen h n A)) :
    Γ(U.toScheme,A) ≃ₗ[Γ(U.toScheme,A)] Γ(U.toScheme,A) :=
  let Z := z.some
  LinearEquiv.smulOfUnit (Z.P.multiplier_unit Z.inside hc Z.nonempty.choose_spec
    (Pfaffian.pulledRank (i := i) (r := r) U.ι (fun y => h y.property)) Z.D).unit

theorem axisTriv_apply (z : Nonempty (d.AxisOpen h n A)) (v : Γ(U.toScheme,A)) :
    d.axisTriv h n hc z v = z.some.P.multiplier z.some.inside * v := rfl

def normalize : BasisComparison (SheafOfModules.unit U.toScheme.ringCatSheaf)
    (SheafOfModules.unit U.toScheme.ringCatSheaf) where
  good A := Nonempty (d.AxisOpen h n A)
  down z a := ⟨z.some.restrict a⟩
  cover := d.axis_cover h n
  linear _ z := d.axisTriv h n hc z
  comm := by
    intro A B z a v
    let b : Nonempty (d.AxisOpen h n B) := ⟨z.some.restrict a⟩
    change d.axisTriv h n hc b (restriction a (show Γ(U.toScheme,A) from v)) =
      restriction a (d.axisTriv h n hc z v)
    rw [axisTriv_apply,axisTriv_apply,map_mul,Chart.multiplier_res,
      b.some.P.multiplier_eq b.some.inside z.some.P (a.trans z.some.inside)]

end Data
end Cone
end
end RationalCurves
