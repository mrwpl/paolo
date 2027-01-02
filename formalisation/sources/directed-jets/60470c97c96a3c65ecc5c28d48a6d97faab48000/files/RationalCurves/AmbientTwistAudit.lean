import RationalCurves.AmbientPolarization

/-! Independent type check of relative ampleness with the factorial,
the actual pulled line, and all affine opens of the base. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open Cone

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X) (k : ℕ)

theorem factorial_twist_checked :
    let Z := Scheme.weightedSymAlgebra (Ambient.blocks ((Scheme.Modules.pullback f).obj (M d.e)) k (d.N+1))
    let η := (Scheme.relativeProj Z).hom
    let L := Scheme.relativeProj.twist Z (Nat.factorial k : ℤ)
    ∃ h : L.IsLineBundle, IsProper η ∧
      ∀ B : C.affineOpens, letI := h; IsAmple ((Scheme.Modules.pullback (η ⁻¹ᵁ B.1).ι).obj L) := by
  exact ⟨d.polarized f k,d.proper f k,d.relative_ample f k⟩

#check @factorial_twist_checked
#check @WeightedAtlas.chart_ample
#check @WeightedAtlas.ample_pull
#print axioms factorial_twist_checked
#print axioms WeightedAtlas.tw_line
#print axioms WeightedAtlas.affine
#print axioms WeightedAtlas.twist_line
#print axioms WeightedAtlas.absolute_ample
#print axioms WeightedAtlas.chart_ample
#print axioms WeightedAtlas.ample_pull_chart
#print axioms WeightedAtlas.ample_pull
#print axioms Ambient.divides
#print axioms Ambient.twist
#print axioms Ambient.twist_line_bundle
#print axioms Ambient.factorial_line
#print axioms Cone.Data.polarized
#print axioms Cone.Data.proper
#print axioms Ambient.twist_ample
#print axioms Cone.Data.curveLine
#print axioms Cone.Data.projective
#print axioms Cone.Data.polarization
#print axioms Cone.Data.relative_ample
end
end RationalCurves
