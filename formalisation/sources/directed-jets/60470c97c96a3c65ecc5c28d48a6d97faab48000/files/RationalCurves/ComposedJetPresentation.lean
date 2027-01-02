import RationalCurves.PullJetPresentation

/-! The comparison on an arbitrary ambient section. Scalar
extension to an open immersion reflects vanishing. -/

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

theorem here_apply (s : Γ(Ambient.pulled (M d.e) k (d.N+1) m f,A)) :
    ((d.cocycle n hc r k l hl m).onPull P g c
      ((d.here n hc r k l hl m f j g e).app B
        (pullbackSectionsOn j _ A B b s))).val =
      MvPolynomial.map (j.appLE A B b).hom (tupleMap (induced P.tuple (P.coeffs f a))
        (Ambient.pulledChart k (d.N+1) m P.patch.frame f a s).val) := by
  let ρ := (j.appLE A B b).hom
  let D := d.cocycle n hc r k l hl m
  let φ := d.here n hc r k l hl m f j g e
  let F : Γ(Ambient.pulled (M d.e) k (d.N+1) m f,A) →ₛₗ[ρ]
      (Weights.jet k).space Γ(T,B) (r+1) m :=
    { toFun := fun v => D.onPull P g c (φ.app B (pullbackSectionsOn j _ A B b v))
      map_add' := by intros; rw [map_add,map_add,map_add]
      map_smul' := by intros; rw [pullbackSectionsOn_smul_native,Hom.app_smul,_root_.map_smul] }
  let H := Jets.restriction (induced_graded P.graded (P.coeffs f a)) m
  let G := ((Weights.jet k).restrictPolynomial ρ m (r+1)).comp
    (H.comp (Ambient.pulledChart k (d.N+1) m P.patch.frame f a).toLinearMap)
  suffices F = G from congrArg Subtype.val (DFunLike.congr_fun this s)
  apply (((Ambient.basisT k (d.N+1) m P.patch.frame).pullFrame f).basis A a).ext
  intro z
  apply Subtype.ext
  refine (d.here_on_basis n hc r k l hl m P f j g e a b c z).trans ?_
  change _ = ((Weights.jet k).restrictPolynomial ρ m (r+1)
    (H (Ambient.pulledChart k (d.N+1) m P.patch.frame f a
      ((((Ambient.basisT k (d.N+1) m P.patch.frame).pullFrame f).basis A a) z)))).val
  rw [Ambient.pulledChart_basis]
  rfl

end
end RationalCurves.Cone.Data
