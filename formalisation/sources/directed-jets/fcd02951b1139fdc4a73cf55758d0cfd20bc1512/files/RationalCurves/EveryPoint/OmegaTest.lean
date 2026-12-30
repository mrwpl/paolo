import RationalCurves.EveryPoint.Transport
import RationalCurves.EveryPoint.ResidualRestriction
import RationalCurves.TangentByForms

/-! Testing conormal forms in a field commutes with shrinking an
affine open. Two evaluations coincide as soon as they agree on
the differentials of its regular functions. -/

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

open Pfaffian
variable {K F : Type u} [Field K] [Field F] [Algebra K F]
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
    {U A : X.Opens} {g : Γ(X,U) →+* F} {a : Γ(X,A) →+* F}
    {D : Derivation K F F}

abbrev Eval (g : Γ(X,U) →+* F) (D : Derivation K F F)
    (z : Γ(Omega (overField K X),U) →ₛₗ[g] F) : Prop :=
  ∀ x, z (Tangent.d (overField K X) x) = D (g x)

theorem eval_restrict (j : A ≤ U) (h : a.comp (restriction j) = g)
    (z : Γ(Omega (overField K X),A) →ₛₗ[a] F) (hz : Eval a D z) :
    ∃ z' : Γ(Omega (overField K X),U) →ₛₗ[g] F, Eval g D z' ∧
      ∀ w, z' w = z ((Omega (overField K X)).res j w) := by
  subst g
  let z' : Γ(Omega (overField K X),U) →ₛₗ[a.comp (restriction j)] F :=
    { toFun := fun w => z (sectionRes _ j w)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r w => by rw [map_smulₛₗ,map_smulₛₗ]; rfl }
  refine ⟨z',?_,fun _ => rfl⟩
  intro x
  change z ((Omega (overField K X)).res j _) = _
  rw [EtaleChart.d_res,hz]
  rfl

theorem eval_unique (ha : IsAffineOpen U)
    (z z' : Γ(Omega (overField K X),U) →ₛₗ[g] F) (hz : Eval g D z) (hz' : Eval g D z') :
    z = z' := by
  ext w
  have h : w ∈ Submodule.span Γ(X,U) (Set.range (Tangent.d (overField K X) (U := U))) := by
    rw [EtaleChart.differential_span (overField K X) (A := ⊤) le_top (isAffineOpen_top _) ha]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem v hv => obtain ⟨x,rfl⟩ := hv; rw [hz,hz']
  | zero => rw [map_zero,map_zero]
  | add x y hx hy ix iy => rw [map_add,map_add,ix,iy]
  | smul r x hx ix => rw [map_smulₛₗ,map_smulₛₗ,ix]

end EveryPoint
end
end RationalCurves
