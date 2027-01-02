import RationalCurves.PullFreeTwist

/-! On a free chart the projection onto the directed jet
sheaf and restriction to the closure have precisely the
same section kernel. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)


variable {d f} {n r k : ℕ} (P Q : d.Plot f n r k)
variable [IsIntegral C] [NeZero k]

variable (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)

include hk hl in
theorem onto_free :
    Function.Surjective ((P.restriction ℓ).app Q.site.toOpens) := by
  intro t
  obtain ⟨s,h⟩ := P.covers_free Q ℓ hk hl (P.readFree Q ℓ t)
  exact ⟨s,(P.readFree_bijective Q ℓ hk hl).1 h⟩

include hk hl in
theorem vanish_iff (s : Γ(source d f k ℓ,Q.site.toOpens)) :
    (P.restriction ℓ).app Q.site.toOpens s = 0 ↔
      Q.cut ((graded d f k).ofPiece Q.site.toOpens (ℓ*k.factorial) s) = 0 := by
  have h0 : (P.restriction ℓ).app Q.site.toOpens 0 = 0 := map_zero _
  rw [← h0,← (P.readFree_bijective Q ℓ hk hl).1.eq_iff,P.read_eval Q ℓ,P.read_eval Q ℓ]
  have hinj := (Q.twist_bijective hk (dvd_mul_left k.factorial ℓ)
    (Nat.mul_pos hl (Nat.factorial_pos k))).1
  refine (hinj.eq_iff (a := Q.substitute ℓ s) (b := Q.substitute ℓ 0)).trans ?_
  rw [Subtype.ext_iff]
  have e : (Q.substitute ℓ 0).val = 0 := by
    unfold substitute
    dsimp only
    rw [map_zero]
    exact map_zero Q.cut
  rw [e]
  exact Iff.rfl

include hk hl in
theorem same_kernel [SmoothOfRelativeDimension n (overField K X)] (hc : CharZero K ∨ IsIso i)
    (h : ∀ x : C, f x ∈ Pfaffian.splitOpen i r) (s : Γ(source d f k ℓ,Q.site.toOpens)) :
    (P.restriction ℓ).app Q.site.toOpens s = 0 ↔
      (d.toDirected f n hc r k h (ℓ*k.factorial)).app Q.site.toOpens s = 0 := by
  rw [P.vanish_iff Q ℓ hk hl,d.kernel_cut f n hc r k h (ℓ*k.factorial) Q]

end
end RationalCurves.Cone.Data.Plot
