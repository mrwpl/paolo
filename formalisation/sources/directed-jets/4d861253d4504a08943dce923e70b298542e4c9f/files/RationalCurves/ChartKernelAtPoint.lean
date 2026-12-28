import RationalCurves.DirectedProjectiveAtlas
import RationalCurves.BlockPrimeTest

/-! Over the chosen affine centre the homogeneous prime comes
from the free chart. Consequently it contains the full kernel
of the directed equations, not only their set-theoretic values. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200
open Jets Ambient
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable {f : C ⟶ X}

namespace Plot
variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]

variable {Z : Scheme.{u}} (j : Z ⟶ P.total) (z : Z) (hz : (j ≫ P.π) z ∈ P.site.toOpens)

abbrev atPoint := Block.prime (j ≫ P.ι) P.site.2 z hz

theorem chart_point : ∃ y : Proj P.degree, P.atPoint j z hz = P.closed y := by
  have he : j z ∈ (P.chart P).opensRange := by rw [P.chart_range]; exact hz
  obtain ⟨y,hy⟩ := he
  refine ⟨y,?_⟩
  let S := Ambient.algebra (d.curveLine f) k (d.N+1)
  let A : C.affineOpens := ⟨P.site.toOpens,P.site.2⟩
  let h := (d.gradedRing f k).projChart P.site
  apply h.isOpenEmbedding.injective
  have ht : h (P.atPoint j z hz) = P.ι (j z) := by
    let t : ((Scheme.relativeProj S).hom ⁻¹ᵁ A.1).toScheme := ⟨(j ≫ P.ι) z,hz⟩
    exact congrArg (fun l : ((Scheme.relativeProj S).hom ⁻¹ᵁ A.1).toScheme ⟶
      (Scheme.relativeProj S).left => l t) (Scheme.relativeProj.affineIso_hom_chart S A)
  rw [ht,← hy]
  exact congrArg (fun l : Proj P.degree ⟶ (d.projective f k).left => l y) (P.chart_ι P)

theorem kernel_mem (w : (algebra (d.curveLine f) k (d.N+1)).sectionsRing P.site.toOpens)
    (hw : P.cut w = 0) : w ∈ (P.atPoint j z hz).asHomogeneousIdeal := by
  obtain ⟨y,hy⟩ := P.chart_point j z hz
  rw [hy]
  change P.cut w ∈ y.asHomogeneousIdeal
  rw [hw]
  exact y.asHomogeneousIdeal.zero_mem

end Plot
end
end RationalCurves.Cone.Data
