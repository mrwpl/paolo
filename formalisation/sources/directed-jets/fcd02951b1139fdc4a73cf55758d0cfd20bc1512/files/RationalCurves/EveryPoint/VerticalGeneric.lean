import RationalCurves.EveryPoint.OmegaOpen
import RationalCurves.EveryPoint.VerticalChain
import RationalCurves.EvaluateOnTarget

/-! The polynomial differential identities kill every vertical vector
over the surface function field on any affine around its image. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open Data.Chart

variable {K : Type u} [Field K] {B S : Scheme.{u}} [IsIntegral S] [IsIntegral B]
    [B.Over (Spec (CommRingCat.of K))] [S.Over (Spec (CommRingCat.of K))]
    (p : S ⟶ B) [IsDominant p]

theorem base_constants (hp : p ≫ overField K B = overField K S) :
    (Scheme.dominantFunctionFieldMap p).hom.comp (constantsAt K B) = constantsAt K S := by
  have ha : (𝟙 B) (genericPoint B) ∈ (⊤ : B.Opens) := trivial
  have hb : (p ≫ 𝟙 B) (genericPoint S) ∈ (⊤ : B.Opens) := trivial
  rw [← atGeneric_field (𝟙 B) (Category.id_comp _) _ ha, ← RingHom.comp_assoc,
    atGeneric_dominant p _ _ ha hb]
  exact atGeneric_field _ (by rw [Category.comp_id,hp]) _ hb

open AffinePoint
variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
    [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}

theorem vertical_generic (A : d.Chart n r)
    (g : S ⟶ X) (hg : g ≫ overField K X = overField K S)
    (hp : p ≫ overField K B = overField K S)
    {α : Γ(X,A.c.base) →+* B.functionField} (Q : Fin (d.N+1) → Polynomial B.functionField)
    (hQ : A.ExtendedSolution (constantsAt K B) α b Q)
    (hpt : A.PolynomialPoint p Q (genericTest S ≫ g))
    [Algebra K S.functionField] (hK : constantsAt K S = algebraMap K S.functionField)
    (D : Derivation K S.functionField S.functionField)
    (hd : ∀ a, D (Scheme.dominantFunctionFieldMap p a) = 0)
    {U : X.Opens} (hu : IsAffineOpen U) (hx : g (genericPoint S) ∈ U) :
    Kills i (atGeneric g U hx) D := by
  obtain ⟨θ,δ,hθ,he,hpt,eq⟩ := hpt
  have hA : g (genericPoint S) ∈ A.target := by
    have t := lands A.target_affine δ (show IsLocalRing.closedPoint S.functionField ∈
      (⊤ : (Spec S.functionField).Opens) from trivial)
    change point A.target_affine δ _ ∈ A.target at t
    rw [← hpt,Scheme.Hom.comp_apply,genericTest] at t
    erw [Scheme.fromSpecStalk_closedPoint] at t
    exact t
  have hh := point_inj A.target_affine ((point_generic g A.target_affine hA).trans hpt)
  subst δ
  obtain ⟨hc,hu',_,_,hω,_⟩ := hQ
  have hn : θ (Q A.l) ≠ 0 := by
    intro h
    have h' := hθ (h.trans θ.map_zero.symm)
    apply hu'
    rw [← hc,h',Polynomial.coeff_zero]
  have hv : ∀ a, D (θ (Polynomial.C a)) = 0 := by
    intro a
    rw [← RingHom.comp_apply,he]
    exact hd _
  have hρ : θ.comp (Polynomial.C.comp (constantsAt K B)) = algebraMap K S.functionField := by
    rw [← RingHom.comp_assoc,he,base_constants p hp,hK]
  apply kills_change_chart g hg hK D hA hx hu A.split A.basis
  intro z hz
  apply A.euler_suffices _ z
  intro a
  unfold Eval at hz
  simp only [hz,atGeneric_field g hg,hK]
  exact vertical_form θ D hv (constantsAt K B) hρ _ Q (hω a) _ _ hn eq

end EveryPoint
end
end RationalCurves
