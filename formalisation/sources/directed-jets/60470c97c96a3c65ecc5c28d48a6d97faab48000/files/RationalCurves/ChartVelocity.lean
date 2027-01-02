import RationalCurves.DirectedGraph
import RationalCurves.JetVelocity

/-! The velocity of a truncated arc on an affine chart of the smooth
morphism. This is a tangent vector over the order-(k-1) arc. It is
characterized on all differentials, including functions not in the
coordinate list. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Jets Polynomial
universe u v
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r k : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {R : Type v} [CommRing R] (α : Γ(S,c.base) →+* R)
  (P : Γ(X,c.domain) →+* Trunc R (k+1))

def OverBase : Prop :=
  ∀ x, P (c.φ x) = reduce (k+1) (Polynomial.C (α x))

theorem velocity (h : c.OverBase α P) :
    ∃! z : Γ(Omega p,c.domain) →ₛₗ[lower P] Trunc R k,
      ∀ x, z (Tangent.d p x) = speed (P x) := by
  letI := c.φ.toAlgebra
  obtain ⟨Z,hZ⟩ := speed_exists α P h
  refine ⟨Z.comp c.formsIso.toLinearMap,?_,?_⟩
  · intro x
    change Z (Omega_appIso p c.baseAffine c.affine c.overBase (Tangent.d p x)) = _
    rw [Omega_appIso_d]
    exact hZ _
  · intro z hz
    apply c.basis.ext
    intro j
    rw [c.basis_apply,hz]
    change _ = Z (Omega_appIso p c.baseAffine c.affine c.overBase
      (Tangent.d p (c.functions j)))
    rw [Omega_appIso_d]
    exact (hZ _).symm

def BasedArc : Prop :=
  c.OverBase α P ∧ ∀ x, atZero k (P x) = α (c.σ x)

def DirectedArc : Prop :=
  c.BasedArc α P ∧ ∃ z : Γ(Omega p,c.domain) →ₛₗ[lower P] Trunc R k,
    (∀ x, z (Tangent.d p x) = speed (P x)) ∧ c.Directed z

def u (a : Fin r) := c.center (c.selected a)
def w (j : c.Transverse) := c.center j.val

theorem directed_iff :
    c.DirectedArc α P ↔ c.BasedArc α P ∧
      ∀ j, speed (P (c.w j)) =
        ∑ a, lower P (c.L j a) * speed (P (c.u a)) := by
  constructor
  · rintro ⟨h,z,hz,hdir⟩
    have k := (c.graph z).mp hdir
    simp only [hz] at k
    exact ⟨h,k⟩
  · rintro ⟨h,H⟩
    obtain ⟨z,hz,_⟩ := c.velocity α P h.1
    refine ⟨h,z,hz,(c.graph z).mpr ?_⟩
    simp only [hz]
    exact H

end
end RationalCurves.EtaleChart.Coordinates
