import RationalCurves.CoordinateBasis
import Mathlib.Logic.Equiv.Set

/-! The selected covectors are a basis of the dual of the lifted
directions. Separate the transverse variables without a choice of rank
formula for the complement. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module
universe u
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)

abbrev Transverse := ↥((Set.range c.selected)ᶜ : Set (Fin n))

def order : Fin r ⊕ c.Transverse ≃ Fin n := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective c.selected c.selected.injective)
    (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range c.selected))

@[simp] theorem order_u (j : Fin r) : c.order (.inl j) = c.selected j := rfl
@[simp] theorem order_w (j : c.Transverse) : c.order (.inr j) = j.val := rfl

theorem transverse_empty (h : n = r) : IsEmpty c.Transverse := by
  have hf := (Fintype.bijective_iff_injective_and_card c.selected).mpr
    ⟨c.selected.injective,by simp [h]⟩
  exact ⟨fun j => j.property (hf.2 j.val)⟩

def row (j : Fin n) := restrictDirections c.vectors (c.basis j)

def restrictedBasis :
    Basis (Fin r) Γ(X,c.domain) (Fin r → Γ(X,c.domain)) :=
  let h := ((Pi.basisFun Γ(X,c.domain) (Fin r)).is_basis_iff_det).mpr c.selected_unit
  Basis.mk h.1 h.2.ge

theorem restrictedBasis_apply (j : Fin r) :
    c.restrictedBasis j = c.row (c.selected j) := by
  rw [row,basis_apply]
  simp [restrictedBasis]

def L (j : c.Transverse) (b : Fin r) :=
  c.restrictedBasis.repr (c.row j.val) b

theorem row_formula (j : c.Transverse) :
    ∑ b, c.L j b • c.row (c.selected b) = c.row j.val := by
  simp only [L,← restrictedBasis_apply]
  exact c.restrictedBasis.sum_repr _

end
end RationalCurves.EtaleChart.Coordinates
