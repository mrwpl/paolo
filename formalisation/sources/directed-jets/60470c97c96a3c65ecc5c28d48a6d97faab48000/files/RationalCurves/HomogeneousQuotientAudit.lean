import RationalCurves.RestrictToJets

/-! Exact section-level formulation of the homogeneous quotient on
every chart subopen, also after base change. -/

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

variable {d} {k n : ℕ} [NeZero k] {Y : Scheme.{u}} (l : Y ⟶ X)
  (P : d.Param n r k) {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base)

def writtenOn :
    Ideal (MvPolynomial (Fin k × Fin (d.N+1)) Γ(Y,A)) :=
  let α := (l.appLE P.patch.c.base A a).hom
  let z := raw k (fun j => α (P.patch.c.σ (P.patch.w j)))
  let scalarBase := (C : Γ(Y,A) →+* Parameters k (Fin (d.N+1)) Γ(Y,A)).comp
    (α.comp (fieldOn K P.patch.c.base))
  Ideal.span (Set.range (Sum.elim
    (fun a : d.equations.ι × Fin (k+1) =>
      term (eval₂Hom (((reduce (k+1)).comp Polynomial.C).comp scalarBase) z (d.equations.F a.1)) a.2)
    (fun b : Fin d.system.count × Fin k =>
      term (∑ j, eval₂Hom (((reduce k).comp Polynomial.C).comp scalarBase)
        (fun l => cut (Nat.le_succ k) (z l)) ((d.system.polynomial b.1).coeff j) *
        reduce k (Polynomial.derivative (rep (z j)))) b.2)))

theorem writtenOn_eq :
    writtenOn l P a = (P.patch.family.base (P.coeffs l a)).ideal k := by
  dsimp only [writtenOn,Family.ideal]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext z
  rcases z with (⟨_,_⟩|⟨_,_⟩) <;> rfl

variable [SmoothOfRelativeDimension n (overField K X)]
  (hc : CharZero K ∨ IsIso i) (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r) (m : ℕ)

theorem kernel_on_checked
    (p : weightedHomogeneousSubmodule Γ(Y,A) (fun x : Fin k × Fin (d.N+1) => x.1.val+1) m) :
    (d.restrictJets n hc r k l hl m).app A
      ((d.ambientSystem n hc r k l hl m).realize P a p) = 0 ↔ p.val ∈ writtenOn l P a := by
  rw [writtenOn_eq]
  exact d.restrict_zero n hc r k l hl m P a p

def quotient_on_checked :
    let S := weightedHomogeneousSubmodule Γ(Y,A) (fun x : Fin k × Fin (d.N+1) => x.1.val+1) m
    (↥S ⧸ (((writtenOn l P a).restrictScalars Γ(Y,A)).comap S.subtype)) ≃ₗ[Γ(Y,A)]
    Γ(d.directed n hc r k l hl m,A) := by
  rw [writtenOn_eq]
  exact d.equationQuotient n hc r k l hl m P a

#check @Cone.Data.restrictJets_epi
#check @Cone.Data.restrict_on
#check @kernel_on_checked
#print axioms writtenOn
#print axioms writtenOn_eq
#print axioms kernel_on_checked
#print axioms quotient_on_checked
#print axioms Jets.Family.base
#print axioms Jets.induced
#print axioms Jets.push_twice
#print axioms Jets.Family.IsChart.base
#print axioms Jets.induced_graded
#print axioms Jets.induced_X
#print axioms Jets.induced_C
#print axioms Jets.induced_natural
#print axioms Jets.rescale
#print axioms Jets.rescale_X
#print axioms Jets.rescale_C
#print axioms Jets.Transports.compat
#print axioms Jets.rescale_comp
#print axioms Jets.rescale_one
#print axioms Jets.rescale_map
#print axioms Jets.rescale_graded
#print axioms Jets.rescalePiece
#print axioms WeightCocycle.Arrow.onValues
#print axioms WeightCocycle.Arrow.onValues_res
#print axioms WeightCocycle.Arrow.before
#print axioms WeightCocycle.Arrow.hom
#print axioms WeightCocycle.Arrow.hom_unit
#print axioms WeightCocycle.Arrow.before_display
#print axioms WeightCocycle.Arrow.on_realize
#print axioms WeightCocycle.Arrow.epi
#print axioms ScalarChanges.ambient
#print axioms Cone.Data.ratios
#print axioms Cone.Data.ambientSystem
#print axioms Cone.Data.ambientSections
#print axioms Cone.Data.quotientArrow
#print axioms Cone.Data.restrictJets
#print axioms Cone.Data.restrictJets_epi
#print axioms Cone.Data.equationQuotient
#print axioms Cone.Data.restrict_on
#print axioms Cone.Data.restrict_zero

end
end RationalCurves
