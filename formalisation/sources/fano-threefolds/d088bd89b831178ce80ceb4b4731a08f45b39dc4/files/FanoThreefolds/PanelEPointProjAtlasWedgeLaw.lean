import FanoThreefolds.PanelEPointProjAtlasOpenComparison

noncomputable section

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelE.PointCover
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas.ChartGluing

universe u v
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))

/-- Evaluate an actual local anticanonical section on three exact differentials. -/
def valueOnTriple (U : X.Opens) (hU : IsAffineOpen U)
    (x : Sec s (sheafDual (canonicalBundle s)) U) (a : Fin 3 → Γ(X,U)) : Γ(X,U) :=
  actualDualCoordinates s U hU x (exteriorPower.ιMulti Γ(X,U) 3 fun i =>
    CommRingCat.KaehlerDifferential.d (f := openCoeffHom s U) (a i))

/-- The coefficient formula for a specified section map and the specified chart ring map. -/
def WedgeLaw {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : K ⊗[k] Sec s (sheafDual (canonicalBundle s)) U ≃ₗ[K]
      Sec t (sheafDual (canonicalBundle t)) V) (φ : Γ(X,U) →+* Γ(Y,V)) : Prop :=
  ∀ (c : K) (x : Sec s (sheafDual (canonicalBundle s)) U) (a : Fin 3 → Γ(X,U)),
    valueOnTriple t V hV (e (c ⊗ₜ[k] x)) (fun j => φ (a j)) =
      openCoeffHom t V c * φ (valueOnTriple s U hU x a)

set_option maxRecDepth 2048 in
theorem wedgeLaw_of_chart {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (p : Chart s t U V) (φ : Γ(X,U) →+* Γ(Y,V)) (hr : CoefficientChange.ringMap p.rings = φ) :
    WedgeLaw s t hU hV (sectionEquiv s t p) φ := by
  intro c x a
  unfold valueOnTriple
  exact sectionEquiv_wedge s t p φ hr c x a

end FanoThreefolds.PanelE.PointProjAtlas.ChartGluing
