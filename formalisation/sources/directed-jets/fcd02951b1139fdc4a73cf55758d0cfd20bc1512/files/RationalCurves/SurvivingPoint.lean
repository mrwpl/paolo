import RationalCurves.MinorPrime
import RationalCurves.ChartKernelAtPoint
import RationalCurves.TruncatedHorizontal
import RationalCurves.PulledSeedFrame
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.UnitNonvanishingSection

/-! The *same* minor works throughout a nonempty open of the
horizontal curve, on intersection with the free chart. -/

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

abbrev centreCoeffs := (P.param.coeffs f P.inside) ∘ P.param.patch.seedValues

def test (q : Fin k) (I J : Fin (Block.size q) → Fin (d.N+1)) :=
  Block.minor (P.param.frame f) P.inside q I J P.centreCoeffs

open CurveDegree

variable (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hR : topologicalKrullDim R.scheme ≤ 1)
    (j : R.scheme ⟶ P.total)

theorem surviving (hn : along R hR (j ≫ P.ι) (d.polarization f k) < 0) :
    ∃ (q : Fin k) (I J : Fin (Block.size q) → Fin (d.N+1))
      (U : R.scheme.Opens), genericPoint R.scheme ∈ U ∧
      ∀ z ∈ U, ∀ hz : (j ≫ P.π) z ∈ P.site.toOpens,
        P.test q I J ∉ (P.atPoint j z hz).asHomogeneousIdeal := by
  let g := j ≫ P.π
  let l := j ≫ P.ι
  let s := d.seedAlong f g
  obtain ⟨q,I,J,h⟩ := Block.nonzero_minor R hR l s hn (d.seed_spans f g)
  let E := Block.doubleLine l q
  let t := Block.cross l s q I J
  have he : t ≠ 0 := by
    have a := h ⊤ ⟨⟨genericPoint R.scheme,trivial⟩⟩
    rwa [res_self] at a
  have hη := mem_nonvanishingLocus_of_maximalIdeal_eq_bot E t (genericPoint R.scheme)
    (maximalIdeal_stalk_genericPoint_eq_bot R.scheme) (germ_nonzero R E t he)
  refine ⟨q,I,J,E.nonvanishingLocus t,hη,fun z hz hA => ?_⟩
  exact (Block.detects (P.param.frame f) P.inside q I J P.centreCoeffs l le_rfl
    s (P.param.seed_formula f g P.inside le_rfl) P.site.2 z hA).mp hz

end Plot
end
end RationalCurves.Cone.Data
