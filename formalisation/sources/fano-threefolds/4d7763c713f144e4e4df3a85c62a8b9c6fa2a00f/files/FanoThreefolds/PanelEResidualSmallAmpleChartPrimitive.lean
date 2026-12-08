import FanoThreefolds.PanelEResidualSmallAmpleAtlas
import FanoThreefolds.PanelEPointProjAtlasOpenComparison

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas

universe u v

/-- The change of anticanonical sections is linear over the upper chart ring.
Its values on original sections agree with the given field comparison for this chart. -/
theorem anticanonicalChartPrimitive {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))
    {U : X.Opens} {V : Y.Opens} (p : ChartGluing.Chart s t U V)
    (e : openRingChange s t U V) (rings : p.rings = e)
    (E : K ⊗[k] PointCover.Sec s (sheafDual (canonicalBundle s)) U ≃ₗ[K]
      PointCover.Sec t (sheafDual (canonicalBundle t)) V)
    (sections : E = ChartGluing.sectionEquiv s t p) :
    ∃ D : ChartChange e (sheafDual (canonicalBundle s)) (sheafDual (canonicalBundle t)),
      ∀ x : Γ(sheafDual (canonicalBundle s), U), original e D x =
        E (1 ⊗ₜ[k] (x : PointCover.Sec s (sheafDual (canonicalBundle s)) U)) := by
  subst e
  subst E
  obtain ⟨D, hD⟩ := smallAmple_anticanonicalRingChange s t
    p.affineSource p.affineTarget p.finiteSource p.rings
  exact ⟨D, fun x => hD x⟩

end FanoThreefolds.PanelE.SmallAmpleAtlas
