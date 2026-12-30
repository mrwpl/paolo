import RationalCurves.EveryPoint.FieldReader

/-! Geometric version of the polynomial identities, retaining their
coefficient field and the original chart's scalar map. -/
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


open RationalCurves.EveryPoint
variable {L : Type u} [Field L]

def Chart.ExtendedSolution (ρ : K →+* L) (A : d.Chart n r) (α : Γ(X,A.c.base) →+* L) (b : ℕ)
    (Q : Fin (d.N+1) → Polynomial L) : Prop :=
  (∀ i, (Q i).coeff 0 = α (A.seedValues i)) ∧
  α (A.seedValues A.l) ≠ 0 ∧
  (∀ i, (Q i).natDegree ≤ b) ∧
  (∀ a, MvPolynomial.eval₂Hom (Polynomial.C.comp ρ) Q (d.equations.F a) = 0) ∧
  (∀ j, form ρ (d.system.polynomial j) Q = 0) ∧
  ∃ i, Polynomial.C (α (A.seedValues A.l)) * Q i ≠
      Polynomial.C (α (A.seedValues i)) * Q A.l

namespace Plot.Extension
variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]

variable {Z : Scheme.{u}} (j : Z ⟶ P.total) (z : Z) (hz : (j ≫ P.π) z ∈ P.site.toOpens)
    (b : ℕ) (cut : Block.Cut (j ≫ P.ι) b) (hb : 0 < b) (hk : k = d.system.δ * b)
    (q : Fin k) (I J : Fin (Block.size q) → Fin (d.N+1))

variable (β : P.coordinates →+* L)
abbrev readBase := (coefficientMap P β).comp (P.param.coeffs f P.inside)

include cut hb hk in
theorem solution (ρ : K →+* L) (hα : (readBase P β).comp (fieldOn K P.param.patch.c.base) = ρ)
    (hv : ∀ a ∈ (P.atPoint j z hz).asHomogeneousIdeal, β (P.ambient a) = 0)
    (hm : β (P.ambient (P.test q I J)) ≠ 0) :
    ∃ Q, P.param.patch.ExtendedSolution ρ (readBase P β) b Q := by
  let A := P.param.patch
  let α := readBase P β
  have h : A.family.test α (readTuple P β) :=
    (A.test_iff _ _).mpr (valid_tuple P j z hz β hv)
  have u : α (A.seedValues A.l) ≠ 0 :=
    ((A.unit.map A.c.σ).map α).ne_zero
  have small := cutoff_degree (b := b) (representative h) (by
    intro t ht
    funext i
    rw [representative_coeff]
    exact truncated P j z hz β hv b cut t ht i)
  have e := representative_test ρ h hα
  have e' : (∀ a, reduce (d.system.δ*b+1)
        (MvPolynomial.eval₂Hom (Polynomial.C.comp ρ) (representative h).poly (d.equations.F a)) = 0) ∧
      ∀ j, reduce (d.system.δ*b) (form ρ (d.system.polynomial j) (representative h).poly) = 0 := by
    rw [← hk]
    exact e
  obtain ⟨cone,pf⟩ := polynomial_identities ρ hb d.system.pos (fun a =>
    (d.equations.homogeneous a).totalDegree_le.trans (d.equations.deg_le a)) small e'
  refine ⟨(representative h).poly,(representative h).centre,u,small,cone,pf,?_⟩
  apply (representative h).varies A.l u q I J
  simp only [representative_coeff]
  rw [minor_eq P] at hm
  exact hm

end Plot.Extension
end
end RationalCurves.Cone.Data
