import RationalCurves.WeightedChartAlgebra

/-! Independent expansion of the closed immersion, including the exact
ideal in the ambient coefficient ring and the homogeneous pieces. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

open Jets Cone
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r : ℕ}


open MvPolynomial

def equationsWritten {d : Data i} {n : ℕ} (P : d.Chart n r) (k : ℕ) :
    Ideal (MvPolynomial (Fin k × Fin (d.N+1)) Γ(X,P.c.base)) :=
  let z := raw k (fun j => P.c.σ (P.w j))
  let scalarBase := (C : Γ(X,P.c.base) →+* Parameters k (Fin (d.N+1)) Γ(X,P.c.base)).comp
    (fieldOn K P.c.base)
  Ideal.span (Set.range (Sum.elim
    (fun a : d.equations.ι × Fin (k+1) =>
      term (eval₂Hom (((reduce (k+1)).comp Polynomial.C).comp scalarBase) z (d.equations.F a.1)) a.2)
    (fun b : Fin d.system.count × Fin k =>
      term (∑ j, eval₂Hom (((reduce k).comp Polynomial.C).comp scalarBase)
        (fun l => cut (Nat.le_succ k) (z l)) ((d.system.polynomial b.1).coeff j) *
        reduce k (Polynomial.derivative (rep (z j)))) b.2)))

theorem equationsWritten_eq {d : Data i} {n : ℕ} (P : d.Chart n r) (k : ℕ) :
    equationsWritten P k = P.family.ideal k := by
  dsimp only [equationsWritten,Family.ideal]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext a
  rcases a with (⟨_,_⟩|⟨_,_⟩) <;> rfl

theorem quotient_checked (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ Pfaffian.splitOpen i r) :
    ∃ P : d.Chart n r, x ∈ P.c.base ∧ P.c.base ≤ Pfaffian.splitOpen i r ∧
    ∀ k : ℕ, ∃ φ : MvPolynomial (Fin k × Fin (d.N+1)) Γ(X,P.c.base) →ₐ[Γ(X,P.c.base)]
            MvPolynomial (Fin k × Fin (r+1)) Γ(X,P.c.base),
      Function.Surjective φ ∧ RingHom.ker φ.toRingHom = equationsWritten P k ∧
      (∀ m : ℕ, ∀ p : Parameters k (Fin (d.N+1)) Γ(X,P.c.base), IsWeightedHomogeneous (fun a => a.1.val+1) p m →
          IsWeightedHomogeneous (fun a => a.1.val+1) (φ p) m) ∧
      ∀ m : ℕ, ∀ q : Parameters k (Fin (r+1)) Γ(X,P.c.base), IsWeightedHomogeneous (fun a => a.1.val+1) q m →
        ∃ p : Parameters k (Fin (d.N+1)) Γ(X,P.c.base), IsWeightedHomogeneous (fun a => a.1.val+1) p m ∧ φ p = q := by
  obtain ⟨P,h₁,h₂,h⟩ := d.graded_cover n hc hx
  refine ⟨P,h₁,h₂,fun k => ?_⟩
  obtain ⟨f,_,ha,hg⟩ := h k
  exact ⟨tupleMap (f ∘ P.w),ha.surjective,ha.kernel.trans (equationsWritten_eq P k).symm,
    fun _ _ h => hg.image h,fun _ _ h => hg.preimage ha.surjective h⟩

#check @Cone.Data.graded_cover
#check @Cone.Data.Chart.freeBasis_eval
#check @Jets.Family.IsChart.piece_mk
#print axioms equationsWritten
#print axioms equationsWritten_eq
#print axioms quotient_checked
#print axioms Jets.term
#print axioms Jets.term_reduce
#print axioms Jets.term_ext
#print axioms Jets.term_zero
#print axioms Jets.terms_zero
#print axioms Jets.term_push
#print axioms Jets.speed_push
#print axioms Jets.term_center
#print axioms Jets.term_rep
#print axioms Jets.push_C
#print axioms Jets.raw
#print axioms Jets.block
#print axioms Jets.block_push
#print axioms Jets.block_raw
#print axioms Jets.raw_zero
#print axioms Jets.tuple_ext
#print axioms Jets.record
#print axioms Jets.record_C
#print axioms Jets.record_X
#print axioms Jets.record_raw
#print axioms Jets.solution
#print axioms Jets.Family.scalar
#print axioms Jets.Family.values
#print axioms Jets.Family.forms
#print axioms Jets.Family.test
#print axioms Jets.Family.scalar_push
#print axioms Jets.Family.values_push
#print axioms Jets.Family.forms_push
#print axioms Jets.Family.test_push
#print axioms Jets.Family.relation
#print axioms Jets.Family.ideal
#print axioms Jets.Family.vanishing
#print axioms Jets.Family.vanishing_record
#print axioms Jets.Family.IsChart
#print axioms Jets.push_record
#print axioms Jets.record_origin
#print axioms Jets.Family.IsChart.classifies
#print axioms Jets.tupleMap
#print axioms Jets.tupleMap_X
#print axioms Jets.Family.IsChart.descend
#print axioms Jets.Family.IsChart.bijective
#print axioms Jets.Family.IsChart.equivalence
#print axioms Jets.Family.IsChart.on_mk
#print axioms Jets.Family.IsChart.surjective
#print axioms Jets.Family.IsChart.kernel
#print axioms Jets.scaleT
#print axioms Jets.scale_reduce
#print axioms Jets.scale_const
#print axioms Jets.term_scale
#print axioms Jets.zero_scale
#print axioms Jets.scale_cut
#print axioms Jets.speed_scale
#print axioms Jets.term_const_mul
#print axioms Jets.dilate
#print axioms Jets.dilate_C
#print axioms Jets.dilate_X
#print axioms Jets.dilate_monomial
#print axioms Jets.dilate_apply
#print axioms Jets.formal_coeff
#print axioms Jets.detect_weight
#print axioms Jets.dilate_tuple
#print axioms Jets.Family.scalar_scale
#print axioms Jets.Family.values_scale
#print axioms Jets.Family.forms_scale
#print axioms Jets.Family.value_weight
#print axioms Jets.Family.form_weight
#print axioms Jets.Family.homogeneous
#print axioms Jets.Graded
#print axioms Jets.Graded.commutes
#print axioms Jets.Graded.component
#print axioms Jets.Graded.image
#print axioms Jets.Graded.preimage
#print axioms EtaleChart.Coordinates.scale_arc
#print axioms EtaleChart.Coordinates.Universal
#print axioms EtaleChart.Coordinates.free_raw
#print axioms EtaleChart.Coordinates.equivariant
#print axioms EtaleChart.Coordinates.coefficient_weight
#print axioms Cone.Data.Chart.family
#print axioms Cone.Data.Chart.test_iff
#print axioms Cone.Data.Chart.is_chart
#print axioms Cone.Data.Chart.graded
#print axioms Cone.Data.Chart.universal_exists
#print axioms Jets.Piece
#print axioms Jets.Family.relations
#print axioms Jets.Family.functions
#print axioms Jets.restriction
#print axioms Jets.Family.IsChart.exact_piece
#print axioms Jets.Family.IsChart.onto
#print axioms Jets.Family.IsChart.pieceEquiv
#print axioms Jets.Family.IsChart.piece_mk
#print axioms Jets.Family.IsChart.pieceBasis
#print axioms Jets.Family.IsChart.rank
#print axioms Cone.Data.graded_cover
#print axioms Cone.Data.Chart.freeBasis
#print axioms Cone.Data.Chart.freeBasis_eval

end
end RationalCurves
