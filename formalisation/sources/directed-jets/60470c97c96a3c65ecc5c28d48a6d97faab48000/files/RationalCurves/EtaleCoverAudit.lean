import RationalCurves.EtaleNeighborhood
import RationalCurves.DirectedGraph

/-! Expanded relative chart, basis and graph on arbitrary coefficient
algebras. There is no field or reducedness condition on the velocity ring. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module
open RationalCurves.EtaleChart
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 980000
set_option maxRecDepth 3500

section
variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)

theorem Coordinates_checked [Smooth p] (hs : s ≫ p = 𝟙 S) :
    let f := MvPolynomial.eval₂Hom (p.appLE _ _ c.overBase).hom (c.center ∘ c.order)
    letI := f.toAlgebra
    Algebra.Etale (MvPolynomial (Fin r ⊕ c.Transverse) Γ(S,c.base)) Γ(X,c.domain) ∧
      (s.appLE _ _ c.section_mem).hom.comp f =
        MvPolynomial.eval (0 : Fin r ⊕ c.Transverse → Γ(S,c.base)) ∧
      (∀ j, c.basis j = Tangent.d p (c.center j)) ∧
      (∀ a b, c.restrictedBasis a b =
        dualPair (i.app c.domain (c.vectors.fields.basis c.domain le_rfl b)) le_rfl
          (Tangent.d p (c.center (c.selected a)))) := by
  refine ⟨c.etale c.order,c.origin c.order hs,fun j => (c.center_d j).symm,fun a b => ?_⟩
  rw [c.restrictedBasis_apply,c.center_d]
  rfl

theorem Graph_checked {R : Type v} [CommRing R] {α : Γ(X,c.domain) →+* R}
    (z : Γ(Omega p,c.domain) →ₛₗ[α] R) :
    (∃ v : Fin r → R, ∀ ω, z ω = ∑ j, α (dualPair
      (i.app c.domain (c.vectors.fields.basis c.domain le_rfl j)) le_rfl ω) * v j) ↔
    ∀ j : c.Transverse, z (Tangent.d p (c.center j.val)) =
      ∑ a, α (c.restrictedBasis.repr (EtaleChart.restrictDirections c.vectors
        (Tangent.d p (c.center j.val))) a) * z (Tangent.d p (c.center (c.selected a))) := by
  simp only [c.center_d]
  have h := c.graph z
  simp only [c.center_d] at h
  exact h
end

theorem cone_charts_checked {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))]
    {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
    [Smooth (X ↘ Spec (CommRingCat.of K))] {V : X.Modules}
    (i : V ⟶ dualSheaf (Omega (X ↘ Spec (CommRingCat.of K))))
    [V.IsQuasicoherent] [Mono i] {r n : ℕ}
    [SmoothOfRelativeDimension n (X ↘ Spec (CommRingCat.of K))]
    {x : X} (hx : x ∈ Pfaffian.splitOpen i r)
    {U : (Cone.punctured E).Opens} (hu : Cone.seed E x ∈ U) :
    ∃ c : Coordinates (Cone.π₁ E) (Cone.seed E) (Cone.toFields E i) (n+1) (r+1),
      x ∈ c.base ∧ c.base ≤ Pfaffian.splitOpen i r ∧ c.domain ≤ U ∧
      c.domain ≤ Cone.π₂ E ⁻¹ᵁ Pfaffian.splitOpen i r ∧
      IsAffineOpen c.base ∧ IsAffineOpen c.domain ∧
      c.base ≤ Cone.seed E ⁻¹ᵁ c.domain ∧ c.domain ≤ Cone.π₁ E ⁻¹ᵁ c.base ∧
      (letI := (c.coordinateMap c.order).toAlgebra
       Algebra.Etale (MvPolynomial (Fin (r+1) ⊕ c.Transverse) Γ(X,c.base))
         Γ(Cone.punctured E,c.domain)) := by
  have := Cone.relative_smooth E n
  have := SmoothOfRelativeDimension.smooth (n+1) (Cone.π₁ E)
  obtain ⟨c,hc,hb,hd,h⟩ := Cone.charts E i n hx hu
  exact ⟨c,hc,hb,hd,h,c.baseAffine,c.affine,c.section_mem,c.overBase,c.etale c.order⟩

#check @cone_charts_checked
#check @Coordinates_checked
#check @Graph_checked
#print axioms EtaleChart.unique_lift
#print axioms EtaleChart.prescribe
#print axioms EtaleChart.formallyEtale
#print axioms EtaleChart.pick
#print axioms EtaleChart.select
#print axioms EtaleChart.scalar
#print axioms EtaleChart.scalar_basis
#print axioms EtaleChart.scalar_span
#print axioms EtaleChart.restrict_map
#print axioms EtaleChart.choose_at
#print axioms EtaleChart.differential_span
#print axioms EtaleChart.restrictDirections
#print axioms EtaleChart.restrictDirections_apply
#print axioms EtaleChart.directions_onto
#print axioms EtaleChart.d_coordinates_span
#print axioms EtaleChart.full
#print axioms EtaleChart.block
#print axioms EtaleChart.full_matrix
#print axioms EtaleChart.d_res
#print axioms EtaleChart.full_res
#print axioms EtaleChart.block_res
#print axioms EtaleChart.good_minors
#print axioms EtaleChart.reduction
#print axioms EtaleChart.in_locus
#print axioms EtaleChart.unit_on
#print axioms EtaleChart.neighborhood
#print axioms EtaleChart.around_section
#print axioms EtaleChart.adapt
#print axioms EtaleChart.Coordinates.φ
#print axioms EtaleChart.Coordinates.σ
#print axioms EtaleChart.Coordinates.retract
#print axioms EtaleChart.Coordinates.center
#print axioms EtaleChart.Coordinates.at_section
#print axioms EtaleChart.Coordinates.formsIso
#print axioms EtaleChart.Coordinates.basis
#print axioms EtaleChart.Coordinates.basis_apply
#print axioms EtaleChart.Coordinates.center_d
#print axioms EtaleChart.Coordinates.coordinateMap
#print axioms EtaleChart.Coordinates.origin
#print axioms EtaleChart.Coordinates.etale
#print axioms EtaleChart.Coordinates.Transverse
#print axioms EtaleChart.Coordinates.order
#print axioms EtaleChart.Coordinates.transverse_empty
#print axioms EtaleChart.Coordinates.row
#print axioms EtaleChart.Coordinates.restrictedBasis
#print axioms EtaleChart.Coordinates.restrictedBasis_apply
#print axioms EtaleChart.Coordinates.L
#print axioms EtaleChart.Coordinates.row_formula
#print axioms EtaleChart.prescribeValues
#print axioms EtaleChart.prescribeValues_basis
#print axioms EtaleChart.evaluate_basis
#print axioms EtaleChart.Coordinates.Directed
#print axioms EtaleChart.Coordinates.factors
#print axioms EtaleChart.Coordinates.graph
#print axioms EtaleChart.cover
#print axioms Cone.charts
#print axioms Coordinates_checked
#print axioms Graph_checked
#print axioms cone_charts_checked

end
end RationalCurves
