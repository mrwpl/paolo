import RationalCurves.VelocityInGraph

/-! Version 13, lines 236–268. The actual directed arcs over each base
algebra have exactly k blocks of free coefficients. The proof uses the
recursive relative graph calculation, with a separate empty complement. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Jets Polynomial
universe u v
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r k : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)
  {R : Type v} [CommRing R] (α : Γ(S,c.base) →+* R)

theorem origin_eq (e : s ≫ p = 𝟙 S)
    (x : MvPolynomial (Fin r ⊕ c.Transverse) Γ(S,c.base)) :
    c.σ (c.coordinateMap c.order x) = Jets.origin x :=
  DFunLike.congr_fun (c.origin c.order e) x

theorem unique_arc [Smooth p] (e : s ≫ p = 𝟙 S) (t : Based (0 : Fin r → R) k)
    (h : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : R)) :
    ∃! P : Γ(X,c.domain) →+* Trunc R (k+1), c.DirectedArc α P ∧ c.FreeValues t P := by
  letI := (c.coordinateMap c.order).toAlgebra
  haveI := c.etale c.order
  obtain ⟨⟨w,P⟩,hP,hun⟩ := etale_graph α (α.comp c.σ)
    (origin_map c.σ (c.origin_eq e) α) t c.L h
  have hh : c.ChartGraph α t P w := hP
  obtain ⟨h₁,h₂,_⟩ := c.from_graph α t P hh
  exact ⟨P,⟨h₁,h₂⟩,fun Q hQ =>
    congrArg Prod.snd (hun (c.transverse Q,Q) (c.to_graph α t Q e hQ.1 hQ.2))⟩

def blocks (e : s ≫ p = 𝟙 S) {P : Γ(X,c.domain) →+* Trunc R (k+1)}
    (h : c.BasedArc α P) : Based (0 : Fin r → R) k where
  poly j := rep (P (c.u j))
  centre j := by
    rw [← atZero_reduce (k := k),rep_reduce,h.2,u,c.at_section e,map_zero]
    rfl
  bound _ := rep_bound _

theorem blocks_spec (e : s ≫ p = 𝟙 S) {P : Γ(X,c.domain) →+* Trunc R (k+1)}
    (h : c.BasedArc α P) : c.FreeValues (c.blocks α e h) P :=
  fun _ => (rep_reduce _).symm

theorem blocks_eq (e : s ≫ p = 𝟙 S) {P : Γ(X,c.domain) →+* Trunc R (k+1)}
    (h : c.BasedArc α P) (v : Based (0 : Fin r → R) k) (g : c.FreeValues v P) :
    c.blocks α e h = v := by
  apply Based.ext
  funext j
  exact eq_of_low_degree (rep_bound _) (v.bound j) ((rep_reduce _).trans (g j))

def freeCoordinates [Smooth p] (e : s ≫ p = 𝟙 S)
    (h : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : R)) :
    {P : Γ(X,c.domain) →+* Trunc R (k+1) // c.DirectedArc α P} ≃ Based (0 : Fin r → R) k where
  toFun P := c.blocks α e P.property.1
  invFun t := ⟨(c.unique_arc α e t h).choose,(c.unique_arc α e t h).choose_spec.1.1⟩
  left_inv P := Subtype.ext (((c.unique_arc α e _ h).choose_spec.2 P.val
    ⟨P.property,c.blocks_spec α e P.property.1⟩).symm)
  right_inv t := c.blocks_eq α e _ t (c.unique_arc α e t h).choose_spec.1.2

def affineBlocks [Smooth p] (e : s ≫ p = 𝟙 S)
    (h : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : R)) :
    {P : Γ(X,c.domain) →+* Trunc R (k+1) // c.DirectedArc α P} ≃ (Fin k → Fin r → R) :=
  (c.freeCoordinates α e h).trans (blockEquiv 0 k)

theorem transverse_auto (h : n = r) (P : Γ(X,c.domain) →+* Trunc R (k+1)) :
    c.DirectedArc α P ↔ c.BasedArc α P := by
  haveI := c.transverse_empty h
  rw [c.directed_iff]
  exact ⟨And.left,fun a => ⟨a,isEmptyElim⟩⟩

end
end RationalCurves.EtaleChart.Coordinates
