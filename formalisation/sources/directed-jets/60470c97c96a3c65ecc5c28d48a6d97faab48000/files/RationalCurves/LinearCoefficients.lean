import RationalCurves.AdaptedJetFields

/-! The transition law for linear parts is functorial under every
base morphism, hence also on the regular open and on the test curve. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
variable {X S Y : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)} {A : Y.Opens} {U W : X.Opens}
  [ (Omega p).IsLocallyFree ] [ (Omega p).IsFiniteType ]

variable (c d : Coordinates p s i n r) (l : Y ⟶ S)

def directionChange (a : A ≤ l ⁻¹ᵁ c.base) (b : A ≤ l ⁻¹ᵁ d.base) :=
  ((d.seedFrame l).basis A b).toMatrix ((c.seedFrame l).basis A a)

theorem sum_probe (a : A ≤ l ⁻¹ᵁ c.base) (b : A ≤ l ⁻¹ᵁ d.base)
    (y : Γ(X,d.domain)) (j : Fin r) :
    ∑ t, (l.appLE _ _ b).hom (d.slope t y) * c.directionChange d l a b t j =
      probe i (l ≫ s) (b.trans (Scheme.Hom.preimage_mono l d.section_mem))
        (Tangent.d p y) ((c.seedFrame l).basis A a j) := by
  let v := probe i (l ≫ s) (b.trans (Scheme.Hom.preimage_mono l d.section_mem))
    (Tangent.d p y)
  have h := congrArg v (((d.seedFrame l).basis A b).sum_repr ((c.seedFrame l).basis A a j))
  refine Eq.trans ?_ h
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [_root_.map_smul,smul_eq_mul,mul_comm]
  unfold v
  rw [d.frame_slope]
  rfl

theorem slope_transition (a : A ≤ l ⁻¹ᵁ c.base) (b : A ≤ l ⁻¹ᵁ d.base)
    (x : Γ(X,c.domain)) (y : Γ(X,d.domain))
    (u : W ≤ c.domain) (v : W ≤ d.domain) (h : A ≤ (l ≫ s) ⁻¹ᵁ W)
    (z : Γ(X,W)) (dz : Tangent.d p z = 0)
    (eq : restriction v y = z * restriction u x) (j : Fin r) :
    ∑ t, (l.appLE _ _ b).hom (d.slope t y) * c.directionChange d l a b t j =
      ((l ≫ s).appLE W A h).hom z * (l.appLE _ _ a).hom (c.slope j x) := by
  have hh : Tangent.d p (z * restriction u x) = z • Tangent.d p (restriction u x) := by
    have eq' := (Omega.universalDerivation p).d_mul (X := Opposite.op W) z (restriction u x)
    change Tangent.d p _ = _ • Tangent.d p _ + _ • Tangent.d p z at eq'
    rw [dz,smul_zero,add_zero] at eq'
    exact eq'
  rw [c.sum_probe d,← c.frame_slope l,probe_res _ _ v h,probe_res _ _ u h,
    d_res,d_res,eq,hh,probe_mul,LinearMap.smul_apply,smul_eq_mul]

end
end RationalCurves.EtaleChart.Coordinates
