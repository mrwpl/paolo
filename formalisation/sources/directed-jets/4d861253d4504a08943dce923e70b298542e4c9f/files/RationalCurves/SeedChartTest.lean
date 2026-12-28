import RationalCurves.SeedCharts

/-! The differential congruences on the seed neighbourhood, over any
test ring including the truncated polynomial ring of velocities. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

namespace Data.Chart
variable {d} (P : d.Chart n r)

theorem fst : P.c.domain ≤ parameter d.equations ⁻¹ᵁ P.c.base := by
  rw [parameter_left]
  exact P.c.overBase

abbrev generatorOn := (fibreLine d.equations).res P.fst
  (unitSec (parameter d.equations) (M d.e) P.generator)

theorem trivialize : IsFrame (fibreLine d.equations) P.c.domain P.generatorOn :=
  (isFrame_unitSec_pullback (parameter d.equations) (M d.e) P.frame).restrict P.fst

abbrev w := Projective.inFrame P.trivialize (tupleSection d.equations)

abbrev scalar :=
  (Projective.coordRing (π₂ d.equations ≫ d.e.emb) P.above P.standard).comp
    (Projective.scalarOn K P.l)

theorem unit : IsUnit (P.w P.l) :=
  (scale_tuple d.equations P.trivialize P.above P.standard).1

variable {R : Type v} [CommRing R]

theorem velocities {α : Γ(punctured d.equations,P.c.domain) →+* R}
    (z : Γ(Omega (π₁ d.equations),P.c.domain) →ₛₗ[α] R) :
    P.c.Directed z ↔ ∀ j, (d.system.polynomial j).value (α.comp P.scalar) (α ∘ P.w)
      (fun b => z (Tangent.d (π₁ d.equations) (P.w b))) = 0 := by
  have := smooth_τ d.equations
  exact d.system.test_coordinates (τ d.equations) P.c P.above P.affine P.standard P.split
    P.basis z P.w P.unit (scale_tuple d.equations P.trivialize P.above P.standard).2

open Jets

theorem pfaffian {k : ℕ} (α : Γ(X,P.c.base) →+* R)
    (f : Γ(punctured d.equations,P.c.domain) →+* Trunc R (k+1)) :
    P.c.DirectedArc α f ↔ P.c.BasedArc α f ∧
      ∀ j, (d.system.polynomial j).value ((lower f).comp P.scalar) (lower f ∘ P.w)
        (fun b => speed (f (P.w b))) = 0 := by
  constructor
  · rintro ⟨h,z,hz,hdir⟩
    have e := (P.velocities z).mp hdir
    simp only [hz] at e
    exact ⟨h,e⟩
  · rintro ⟨h,hdir⟩
    obtain ⟨z,hz,_⟩ := P.c.velocity α f h.1
    refine ⟨h,z,hz,(P.velocities z).mpr ?_⟩
    simp only [hz]
    exact hdir

end Data.Chart
end Cone
end
end RationalCurves
