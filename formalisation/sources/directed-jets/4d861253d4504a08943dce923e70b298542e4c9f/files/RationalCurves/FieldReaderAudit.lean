import RationalCurves.FieldReader

/-! The base field, closed point and all chart equations survive specialization. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone Cone.Data Ambient Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3600

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable {f : C ⟶ X}

variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]

variable [IsAlgClosed K] [C.Over (Spec (CommRingCat.of K))]
    [LocallyOfFiniteType (overField K C)]
    {Z : Scheme.{u}} (j : Z ⟶ P.total) (z : Z) (hz : (j ≫ P.π) z ∈ P.site.toOpens)

theorem specialize_expanded (w : P.chartRing) (hw : w ∉ (P.atPoint j z hz).asHomogeneousIdeal)
    (hc : IsClosed ({(j ≫ P.π) z} : Set C)) :
    ∃ β : MvPolynomial (Fin k × Fin (d.N+1)) Γ(C,P.site.toOpens) →+* K,
      (β.comp MvPolynomial.C).comp (fieldOn K P.site.toOpens) = RingHom.id K ∧
      (∀ x, AffinePoint.point P.site.2 (β.comp MvPolynomial.C) x = (j ≫ P.π) z) ∧
      (∀ a ∈ (P.atPoint j z hz).asHomogeneousIdeal, β (P.ambient a) = 0) ∧
      β (P.ambient w) ≠ 0 :=
  P.specialize j z hz w hw hc

theorem specialized_tuple (β : P.coordinates →+* K)
    (hv : ∀ a ∈ (P.atPoint j z hz).asHomogeneousIdeal, β (P.ambient a) = 0) :
    let α := (β.comp MvPolynomial.C).comp (P.param.coeffs f P.inside)
    let t := push β (k+1) ∘ raw k P.centreCoeffs
    (∀ a, atZero k (t a) = α (P.param.patch.seedValues a)) ∧
      (∀ a, MvPolynomial.eval₂Hom (((reduce (k+1)).comp Polynomial.C).comp
        (α.comp (fieldOn K P.param.patch.c.base))) t (d.equations.F a) = 0) ∧
      ∀ l, (d.system.polynomial l).value
        (((reduce k).comp Polynomial.C).comp (α.comp (fieldOn K P.param.patch.c.base)))
        (cut (Nat.le_succ k) ∘ t) (speed ∘ t) = 0 :=
  P.valid_tuple j z hz β hv

#check specialize_expanded
#check specialized_tuple
#check Plot.truncated
#check Plot.minor_eq
#print axioms Specialize.avoid
#print axioms Specialize.centre
#print axioms Specialize.finite
#print axioms Specialize.above_field
#print axioms Cone.Data.Plot.coordinates
#print axioms Cone.Data.Plot.chartRing
#print axioms Cone.Data.Plot.coefficientMap
#print axioms Cone.Data.Plot.fin_map
#print axioms Cone.Data.Plot.specialize
#print axioms Cone.Data.Plot.readTuple
#print axioms Cone.Data.Plot.read_entry
#print axioms Cone.Data.Plot.valid_tuple
#print axioms Cone.Data.Plot.truncated
#print axioms Cone.Data.Plot.minor_eq
#print axioms specialize_expanded
#print axioms specialized_tuple
end
end RationalCurves
