import RationalCurves.EveryPoint.Resolve
import RationalCurves.EveryPoint.MarkedSurface

/-! The resolved family with its strict transform and an inequality
of morphisms witnessing motion along the ruling. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option maxRecDepth 4500

open AffinePoint EveryPoint
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

    [IsAlgClosed K] [IsProper (overField K X)]
    (B : SmoothProjectiveCurve K) (f : B.carrier ⟶ X)
    (h : f (genericPoint B.carrier) ∈ A.c.base)
    (Q : Fin (d.N+1) → Polynomial B.carrier.functionField)

theorem resolved_family (hX : IsProjectiveOver K X)
    (hf : f ≫ overField K X = overField K B.carrier)
    (hQ : A.ExtendedSolution (constantsAt K B.carrier) (atGeneric f A.c.base h) b Q) :
    ∃ (S : SmoothProjectiveSurface K) (β : S.toScheme ⟶ (cylinder B).toScheme)
      (_ : IsBlowupTower β) (U : (cylinder B).toScheme.Opens)
      (_ : IsBlowupTowerAvoiding β (U : Set (cylinder B).toScheme))
      (p : S.toScheme ⟶ B.carrier) (_ : Surjective p)
      (_ : p.IsOver (Spec (CommRingCat.of K))) (g : S.toScheme ⟶ X)
      (_ : g.IsOver (Spec (CommRingCat.of K))) (σ : B.carrier ⟶ S.toScheme),
      p = β ≫ baseMap B ∧ σ ≫ β = zeroMark B ∧ σ ≫ p = 𝟙 B.carrier ∧ σ ≫ g = f ∧
      g ≠ p ≫ f ∧ A.PolynomialPoint p Q (genericTest S.toScheme ≫ g) := by
  obtain ⟨φ,hφ,hx,hm,hne,hpt⟩ := A.marked_surface B f h Q hf hQ
  have hs : zeroMark B ≫ overField K (cylinder B).toScheme = overField K B.carrier := by
    change zeroMark B ≫ baseMap B ≫ overField K B.carrier = _
    rw [← Category.assoc,zeroMark_baseMap,Category.id_comp]
  obtain ⟨S,β,hβ,ha,hd,g,hg,σ,hσ,hσg,he⟩ :=
    resolve_marked B (cylinder B) (zeroMark B) f φ hx hX hs hm
  let p := β ≫ baseMap B
  have e : σ ≫ p = 𝟙 B.carrier := by
    unfold p
    rw [← Category.assoc,hσ,zeroMark_baseMap]
  have hp : Surjective p := ⟨fun y => ⟨σ y,congrArg (fun v : B.carrier ⟶ B.carrier => v y) e⟩⟩
  have hp' : p.IsOver (Spec (CommRingCat.of K)) :=
    ⟨(Category.assoc β (baseMap B) _).trans hβ.isOver.1⟩
  haveI : X.IsSeparated := Scheme.isSeparated_of_isProper_over_field (k := K) X
  refine ⟨S,β,hβ,φ.domain,ha,p,hp,hp',g,hg,σ,rfl,hσ,e,hσg,
    stays_moving β (baseMap B) f g _ he hne,?_⟩
  rw [he]
  exact A.after_dominant β (baseMap B) Q _ hpt

end Data.Chart
end
end RationalCurves.Cone
