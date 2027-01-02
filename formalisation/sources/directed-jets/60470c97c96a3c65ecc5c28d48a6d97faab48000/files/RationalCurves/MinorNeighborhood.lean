import RationalCurves.CoordinateDeterminants
import Mathlib.AlgebraicGeometry.ResidueField

/-! Where both minors are invertible. The selected functions are
defined before taking the residue field and remain available over the
original base. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian
universe u
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X S : Scheme.{u}} {p : X ⟶ S} {V : X.Modules}
  {U B : X.Opens} {A : S.Opens} {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)}

def reduction {y : X} (hy : y ∈ U) : Γ(X,U) →+* X.residueField y :=
  (X.residue y).hom.comp (X.presheaf.germ U y hy).hom

theorem in_locus {y : X} (hy : y ∈ U) {a : Γ(X,U)} (h : reduction hy a ≠ 0) :
    y ∈ X.basicOpen a :=
  (X.mem_basicOpen a y hy).mpr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h)

theorem unit_on {a : Γ(X,U)} (h : B ≤ X.basicOpen a) :
    IsUnit (restriction (h.trans (X.basicOpen_le a)) a) := by
  have hu : IsUnit (restriction (X.basicOpen_le a) a) := X.toRingedSpace.isUnit_res_basicOpen a
  rw [← ring_res_res]
  exact hu.map (restriction h)

theorem neighborhood (G : BundleFrame (Omega p) U (Fin n)) (F : SplitFrame i U r)
    (a : U ≤ p ⁻¹ᵁ A) (hA : IsAffineOpen A) (hU : IsAffineOpen U)
    {y : X} (hy : y ∈ U) :
    ∃ (t : Fin n → Γ(X,U)) (s : Fin r ↪ Fin n) (W : X.Opens),
      y ∈ W ∧ W ≤ U ∧ ∀ {B : X.Opens} (w : B ≤ W) (u : B ≤ U),
        IsUnit (full (G.restrict u) (restriction u ∘ t)) ∧
        IsUnit (block (F.restrict u) (restriction u ∘ t) s) := by
  obtain ⟨t,s,h,k⟩ := good_minors G F (reduction hy) a hA hU
  refine ⟨t,s,X.basicOpen (full G t) ⊓ X.basicOpen (block F t s),
    ⟨in_locus hy h,in_locus hy k⟩,inf_le_left.trans (X.basicOpen_le _),?_⟩
  intro B w u
  rw [full_res,block_res]
  exact ⟨unit_on (w.trans inf_le_left),unit_on (w.trans inf_le_right)⟩

end
end RationalCurves.EtaleChart
