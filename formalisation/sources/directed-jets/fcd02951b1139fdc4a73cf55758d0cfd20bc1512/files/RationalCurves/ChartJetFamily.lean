import RationalCurves.GeometricGraphLifts

/-! One universal directed truncated arc on each adapted affine
neighbourhood. No test-algebra reducedness assumption is required. -/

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

theorem base_change (e : s ≫ p = 𝟙 S) (t : Based (0 : Fin r → R) k)
    (P : Γ(X,c.domain) →+* Trunc R (k+1)) (h : c.DirectedArc α P)
    (g : c.FreeValues t P) {B : Type*} [CommRing B] (f : R →+* B) :
    c.DirectedArc (f.comp α) ((push f (k+1)).comp P) ∧
      c.FreeValues (basedMap f t) ((push f (k+1)).comp P) := by
  letI := (c.coordinateMap c.order).toAlgebra
  have h' := graph_base_change f (c.to_graph α t P e h g)
  obtain ⟨h₁,h₂,_⟩ := c.from_graph (f.comp α) (basedMap f t) _
    (v := (mapLift f (c.transverse P,P)).1) h'
  exact ⟨h₁,h₂⟩

theorem universal [Smooth p] (e : s ≫ p = 𝟙 S) (k : ℕ)
    (units : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : Γ(S,c.base))) :
    ∃ P : Γ(X,c.domain) →+* Trunc (Parameters k (Fin r) Γ(S,c.base)) (k+1),
      c.DirectedArc MvPolynomial.C P ∧
      c.FreeValues (parameters k (Fin r) Γ(S,c.base)) P ∧
      ∀ (R : Type v) [CommRing R] (α : Γ(S,c.base) →+* R)
        (b : Fin k → Fin r → R) (Q : Γ(X,c.domain) →+* Trunc R (k+1)),
        (c.DirectedArc α Q ∧ c.FreeValues ((blockEquiv 0 k).symm b) Q) ↔
          Q = (push (MvPolynomial.eval₂Hom α (fun j => b j.1 j.2)) (k+1)).comp P := by
  let D := Γ(S,c.base)
  let a : D →+* Parameters k (Fin r) D := MvPolynomial.C
  have hu : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : Parameters k (Fin r) D) :=
    units.imp_right fun h j hj => by simpa using (h j hj).map a
  obtain ⟨P,⟨hP,hv⟩,_⟩ := c.unique_arc a e (parameters k (Fin r) D) hu
  refine ⟨P,hP,hv,?_⟩
  intro R _ α b Q
  let f := MvPolynomial.eval₂Hom α (fun j : Fin k × Fin r => b j.1 j.2)
  have hfa : f.comp a = α := by ext; simp [a,f]
  have h := c.base_change a e _ P hP hv f
  rw [hfa, show basedMap f _ = _ from parameters_eval α b] at h
  have hu' : IsEmpty c.Transverse ∨ ∀ j < k, IsUnit (j+1 : R) :=
    units.imp_right fun h j hj => by simpa using (h j hj).map α
  exact ⟨fun hQ => (c.unique_arc α e _ hu').unique hQ h,
    fun hQ => hQ.symm ▸ h⟩

end
end RationalCurves.EtaleChart.Coordinates
