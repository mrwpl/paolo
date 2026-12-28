import RationalCurves.FullTangentFrame
import RationalCurves.EtaleNeighborhood
import RationalCurves.ChartJetFamily

/-! Universal families over the seed section, in exactly the two
characteristic branches of version 13. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Jets RationalCurves.EtaleChart
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

def EtaleChart.Coordinates.Represents {W S : Scheme.{u}} {p : W ⟶ S} {s : S ⟶ W}
    {V : W.Modules} {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)}
    (c : Coordinates p s i n r) (k : ℕ) : Prop :=
  ∃ P : Γ(W,c.domain) →+* Trunc (Parameters k (Fin r) Γ(S,c.base)) (k+1),
    c.DirectedArc MvPolynomial.C P ∧
    c.FreeValues (parameters k (Fin r) Γ(S,c.base)) P ∧
    ∀ (R : Type u) [CommRing R] (α : Γ(S,c.base) →+* R)
      (b : Fin k → Fin r → R) (Q : Γ(W,c.domain) →+* Trunc R (k+1)),
      (c.DirectedArc α Q ∧ c.FreeValues ((blockEquiv 0 k).symm b) Q) ↔
        Q = (push (MvPolynomial.eval₂Hom α (fun j => b j.1 j.2)) (k+1)).comp P

namespace Cone

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  [Smooth (overField K X)] {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))
  [V.IsQuasicoherent] [Mono i] {r : ℕ}

def fieldOn (K : Type u) [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (CommRingCat.of K))] (A : Y.Opens) : K →+* Γ(Y,A) :=
  ((overField K Y).appLE ⊤ A le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

theorem units_of_characteristic_zero [CharZero K] (A : X.Opens)
    (j : ℕ) : IsUnit (j+1 : Γ(X,A)) := by
  have h : IsUnit ((j+1 : ℕ) : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  simpa using h.map (fieldOn K A)

theorem same_rank {n : ℕ} [SmoothOfRelativeDimension n (overField K X)]
    {x : X} (hx : x ∈ Pfaffian.splitOpen i r) [IsIso i] : r = n :=
  (Pfaffian.stalk_on_split hx).symm.trans
    ((rankAtStalk_of_iso (asIso i) x).trans
      (Pfaffian.stalk_on_split (full_split (overField K X) n x)))

theorem directed_family (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ Pfaffian.splitOpen i r)
    {U : (punctured E).Opens} (hu : seed E x ∈ U) :
    ∃ c : Coordinates (π₁ E) (seed E) (toFields E i) (n+1) (r+1),
      x ∈ c.base ∧ c.base ≤ Pfaffian.splitOpen i r ∧ c.domain ≤ U ∧
      c.domain ≤ π₂ E ⁻¹ᵁ Pfaffian.splitOpen i r ∧
      (IsIso i → IsEmpty c.Transverse) ∧ ∀ k, c.Represents k := by
  have := relative_smooth E n
  have := SmoothOfRelativeDimension.smooth (n+1) (π₁ E)
  obtain ⟨c,hc',hb,hd,h⟩ := charts E i n hx hu
  have ht : IsIso i → IsEmpty c.Transverse := fun a =>
    c.transverse_empty (by rw [same_rank i (n := n) hx])
  refine ⟨c,hc',hb,hd,h,ht,fun k => c.universal (seed_left E) k ?_⟩
  rcases hc with hz|hf
  · exact Or.inr (fun j _ => units_of_characteristic_zero (K := K) c.base j)
  · exact Or.inl (ht hf)

end Cone
end
end RationalCurves
