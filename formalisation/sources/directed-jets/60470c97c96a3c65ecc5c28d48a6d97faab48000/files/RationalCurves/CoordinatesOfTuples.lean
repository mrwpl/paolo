import RationalCurves.HomogeneousCongruences

/-! One polynomial parametrization in free blocks represents *all* the
ambient solutions on a seed chart, including over nonreduced rings. -/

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

namespace Data.Chart
variable {d} (P : d.Chart n r)

open Jets
variable {k : ℕ}

def polynomialChart (k : ℕ) : Prop :=
  ∃ Q : Fin (d.N+1) → Trunc (Parameters k (Fin (r+1)) Γ(X,P.c.base)) (k+1),
    P.satisfies MvPolynomial.C Q ∧
    ∀ (R : Type u) [CommRing R] (α : Γ(X,P.c.base) →+* R)
        (x : Fin (d.N+1) → Trunc R (k+1)), P.satisfies α x ↔
      ∃! b : Fin k → Fin (r+1) → R,
        (fun j => push (MvPolynomial.eval₂Hom α (fun i => b i.1 i.2)) (k+1) (Q j)) = x

theorem coordinates (h : P.c.Represents k) : P.polynomialChart k := by
  obtain ⟨f,hf,_,hu⟩ := h
  refine ⟨f ∘ P.w,⟨P.arc_origin _ hf.1,P.arc_cone _ hf.1,
    (P.arc_pfaff _ hf.1).mp hf⟩,?_⟩
  intro R _ α x
  let E := blockEquiv (0 : Fin (r+1) → R) k
  let g := fun b : Fin k → Fin (r+1) → R =>
    (push (MvPolynomial.eval₂Hom α (fun i => b i.1 i.2)) (k+1)).comp f
  have hg (b) : P.c.DirectedArc α (g b) ∧ P.c.FreeValues (E.symm b) (g b) :=
    (hu R α b (g b)).mpr rfl
  change P.satisfies α x ↔ ∃! b, (g b) ∘ P.w = x
  constructor
  · intro hx
    obtain ⟨y,⟨hy,hx'⟩,hy'⟩ := (P.from_tuple α x).mp hx
    let a := P.c.blocks α (seed_left d.equations) hy.1
    have he : y = g (E a) := by
      apply (hu R α (E a) y).mp
      refine ⟨hy,?_⟩
      change P.c.FreeValues (E.symm (E a)) y
      rw [E.symm_apply_apply]
      exact P.c.blocks_spec α (seed_left d.equations) hy.1
    refine ⟨E a,by dsimp only; rw [← he,hx'],?_⟩
    intro b hb
    have eq := hy' (g b) ⟨(hg b).1,hb⟩
    have hv : P.c.FreeValues (E.symm b) y := eq ▸ (hg b).2
    exact (E.apply_symm_apply b).symm.trans
      (congrArg E (P.c.blocks_eq α (seed_left d.equations) hy.1 (E.symm b) hv).symm)
  · rintro ⟨b,rfl,_⟩
    have h₁ := (hg b).1
    exact ⟨P.arc_origin _ h₁.1,P.arc_cone _ h₁.1,(P.arc_pfaff _ h₁.1).mp h₁⟩

end Data.Chart

theorem Data.polynomial_cover (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ Pfaffian.splitOpen i r) :
    ∃ P : d.Chart n r, x ∈ P.c.base ∧ P.c.base ≤ Pfaffian.splitOpen i r ∧
      ∀ k, P.polynomialChart k := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  have := relative_smooth d.equations n
  have := SmoothOfRelativeDimension.smooth (n+1) (π₁ d.equations)
  obtain ⟨P,hP⟩ := d.cover n hx
  refine ⟨P,hP,P.regular,fun k => P.coordinates
    (P.c.universal (seed_left d.equations) k ?_)⟩
  rcases hc with hz|hf
  · exact Or.inr (fun j _ => units_of_characteristic_zero (K := K) P.c.base j)
  · exact Or.inl (P.c.transverse_empty (by rw [same_rank i (n := n) hx]))

end Cone
end
end RationalCurves
