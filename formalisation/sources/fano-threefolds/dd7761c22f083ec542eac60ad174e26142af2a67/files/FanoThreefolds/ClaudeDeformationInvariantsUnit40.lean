import FanoThreefolds.ClaudeDeformationInvariantsUnit39
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Unit 40: reduction of local constancy to curves

Let `B` be a quasi-compact scheme locally of finite type over an algebraically closed field `k`.
Two distinct rational (= closed) points of an irreducible component of `B` lie on an irreducible
closed curve of `B` (`Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem`).  Hence a
property of rational points which propagates along every irreducible closed curve propagates
inside irreducible components, and therefore is locally constant (Unit 39).
-/

open AlgebraicGeometry CategoryTheory
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- **Curve reduction.** A property of rational points propagating along irreducible closed
curves is locally constant on a quasi-compact scheme locally of finite type over an algebraically
closed field. -/
theorem exists_open_iff_of_curves₄₀ {k : Type u} [Field k] [IsAlgClosed k] {B : Scheme.{u}}
    (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b]
    (P : (Spec (.of k) ⟶ B) → Prop)
    (curve : ∀ C : TopologicalSpace.IrreducibleCloseds B,
      topologicalKrullDim (C : Set B) = 1 →
      ∀ x y : Spec (.of k) ⟶ B, x ≫ b = 𝟙 _ → y ≫ b = 𝟙 _ →
        x (IsLocalRing.closedPoint k) ∈ (C : Set B) →
        y (IsLocalRing.closedPoint k) ∈ (C : Set B) → P x → P y)
    (p : Spec (.of k) ⟶ B) (hp : p ≫ b = 𝟙 _) :
    ∃ W : Set B, IsOpen W ∧ p (IsLocalRing.closedPoint k) ∈ W ∧
      ∀ q : Spec (.of k) ⟶ B, q ≫ b = 𝟙 _ → q (IsLocalRing.closedPoint k) ∈ W →
        (P q ↔ P p) := by
  classical
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian B := { __ := LocallyOfFiniteType.isLocallyNoetherian b }
  let ι := {r : Spec (.of k) ⟶ B // r ≫ b = 𝟙 _}
  let pt : ι → B := fun r => r.1 (IsLocalRing.closedPoint k)
  have hclosed : ∀ r : ι, IsClosed ({pt r} : Set B) := fun r => (pointEquivClosedPoint b r).2
  have h : ∀ p q : ι, ∀ Z ∈ irreducibleComponents B, pt p ∈ Z → pt q ∈ Z →
      P p.1 → P q.1 := by
    intro p q Z hZ hpZ hqZ hP
    by_cases hpq : pt p = pt q
    · have : p.1 = q.1 := ext_of_apply_closedPoint_eq b p.2 q.2 hpq
      rwa [← this]
    · let W : TopologicalSpace.IrreducibleCloseds B :=
        ⟨Z, hZ.1, isClosed_of_mem_irreducibleComponents Z hZ⟩
      obtain ⟨C, hC, hpC, hqC⟩ :=
        Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem b W
          (p := pt p) (q := pt q) hpZ hqZ (hclosed p) (hclosed q) hpq
      exact curve C hC p.1 q.1 p.2 q.2 hpC hqC hP
  obtain ⟨W, hW, hpW, hWq⟩ := exists_open_iff_of_component₃₉ pt (fun r => P r.1) h ⟨p, hp⟩
  exact ⟨W, hW, hpW, fun q hq hqW => hWq ⟨q, hq⟩ hqW⟩

end FanoThreefolds.PanelF.Claude20261208
