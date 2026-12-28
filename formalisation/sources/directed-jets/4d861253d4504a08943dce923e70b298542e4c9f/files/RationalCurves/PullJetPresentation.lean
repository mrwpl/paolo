import RationalCurves.JetPresentation

/-! The two concrete paths to the polynomial on the free
jet chart agree on every monomial of the original tensor frame. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules Module
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X Y C T : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i)
variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (r k : ℕ) [NeZero k] (l : Y ⟶ X)
    (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r) (m : ℕ)


variable (P : d.Param n r k) (f : C ⟶ X) (j : T ⟶ C) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l)
  {A : C.Opens} {B : T.Opens}
  (a : A ≤ f ⁻¹ᵁ P.patch.c.base) (b : B ≤ j ⁻¹ᵁ A)
  (c : B ≤ g ⁻¹ᵁ l ⁻¹ᵁ P.patch.c.base)

abbrev here := BaseSquare.transported f j l g e (d.tensors k m)
  (d.projection n hc r k l hl m)

theorem frame_value (z : Fin ((Weights.jet k).count (d.N+1) m)) :
    Ambient.pulledChart k (d.N+1) m P.patch.frame l le_rfl
      (Tangent.along l (d.tensors k m) P.patch.c.base
        ((Ambient.basisT k (d.N+1) m P.patch.frame).basis _ le_rfl z)) =
      (Weights.jet k).monomialFrame m Γ(Y,l ⁻¹ᵁ P.patch.c.base) (d.N+1) z := by
  have h := Ambient.pulledChart_basis k (d.N+1) m P.patch.frame l le_rfl z
  rw [BundleFrame.pullFrame_basis] at h
  have e : ∀ v : Γ(d.tensors k m,P.patch.c.base),
      pullbackSectionsOn l (d.tensors k m) _ _ le_rfl v = Tangent.along l _ _ v :=
    fun _ => res_self _ _
  rw [e] at h
  exact h

theorem here_on_basis (z : Fin ((Weights.jet k).count (d.N+1) m)) :
    ((d.cocycle n hc r k l hl m).onPull P g c
      ((d.here n hc r k l hl m f j g e).app B
        (pullbackSectionsOn j _ A B b
          (((Ambient.basisT k (d.N+1) m P.patch.frame).pullFrame f).basis A a z)))).val =
      MvPolynomial.map (j.appLE A B b).hom (tupleMap (induced P.tuple (P.coeffs f a))
        ((Weights.jet k).monomialFrame m Γ(C,A) (d.N+1) z).val) := by
  let σ := (g.appLE (l ⁻¹ᵁ P.patch.c.base) B c).hom
  let ρ := (j.appLE A B b).hom
  rw [BundleFrame.pullFrame_basis,here,
    BaseSquare.transported_on f j l g e (d.tensors k m) _ a b c,
    d.projection_on n hc r k l hl m P le_rfl, d.frame_value n r k l m P]
  refine (congrArg Subtype.val ((d.cocycle n hc r k l hl m).onPull_realize P g c
    (Jets.restriction (induced_graded P.graded (P.coeffs l le_rfl)) m
      ((Weights.jet k).monomialFrame m Γ(Y,l ⁻¹ᵁ P.patch.c.base) (d.N+1) z)))).trans ?_
  change MvPolynomial.map σ (tupleMap (induced P.tuple (P.coeffs l le_rfl))
    ((Weights.jet k).monomialFrame m Γ(Y,l ⁻¹ᵁ P.patch.c.base) (d.N+1) z).val) = _
  have eq : σ.comp (P.coeffs l le_rfl) = ρ.comp (P.coeffs f a) :=
    BaseSquare.coefficients f j l g e a b c
  rw [induced_natural,induced_natural,eq]
  exact congrArg (tupleMap _) ((congrArg Subtype.val
      ((Weights.jet k).restrictMonomialFrame σ (r := d.N+1) m z)).trans
    (congrArg Subtype.val ((Weights.jet k).restrictMonomialFrame ρ (r := d.N+1) m z)).symm)

end
end RationalCurves.Cone.Data
