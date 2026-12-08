import FanoThreefolds.PanelEPointProjAtlasWedgeLaw

noncomputable section

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelE.PointCover
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas.ChartGluing

universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} {Y : Scheme.{v}} {ι : Type w}
  (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))
  (U : ι → X.Opens) (V : ι → Y.Opens)
  (hU : ∀ i, IsAffineOpen (U i)) (hV : ∀ i, IsAffineOpen (V i))
  (φ : ∀ i, Γ(X,U i) →+* Γ(Y,V i))

/-- A complete-section isomorphism with its actual value on every chart and every
triple of differentials. Unfolding gives the literal exterior-power formula. -/
def CompleteWedgeLaw : Prop :=
  let A := sheafDual (canonicalBundle s)
  let B := sheafDual (canonicalBundle t)
  ∃ E : K ⊗[k] ↑(globalSectionsOverField k s A) ≃ₗ[K] ↑(globalSectionsOverField K t B),
    ∀ (c : K) (x : ↑(globalSectionsOverField k s A)) (i : ι) (a : Fin 3 → Γ(X,U i)),
      actualDualCoordinates t (V i) (hV i)
        (sectionsOverFieldRestrict K t B (le_top : V i ≤ ⊤) (E (c ⊗ₜ[k] x)))
        (exteriorPower.ιMulti Γ(Y,V i) 3 fun q =>
          CommRingCat.KaehlerDifferential.d (f := openCoeffHom t (V i)) (φ i (a q))) =
      openCoeffHom t (V i) c * φ i
        (actualDualCoordinates s (U i) (hU i)
          (sectionsOverFieldRestrict k s A (le_top : U i ≤ ⊤) x)
          (exteriorPower.ιMulti Γ(X,U i) 3 fun q =>
            CommRingCat.KaehlerDifferential.d (f := openCoeffHom s (U i)) (a q)))

set_option maxRecDepth 2048 in
/-- Glue the locally specified coefficient maps and evaluate. All comparisons of
scalar actions and exterior-power arguments are made with the schemes still variable. -/
theorem completeWedgeLaw_of_pieces [Finite ι] (coverU : ⨆ i, U i = ⊤) (coverV : ⨆ i, V i = ⊤)
    (J : LocalComparison s t (sheafDual (canonicalBundle s)) (sheafDual (canonicalBundle t)) U V)
    (e : ∀ i, K ⊗[k] Sec s (sheafDual (canonicalBundle s)) (U i) ≃ₗ[K]
      Sec t (sheafDual (canonicalBundle t)) (V i))
    (hp : ∀ i, J.piece i = e i) (laws : ∀ i, WedgeLaw s t (hU i) (hV i) (e i) (φ i)) :
    CompleteWedgeLaw s t U V hU hV φ := by
  let A := sheafDual (canonicalBundle s)
  let B := sheafDual (canonicalBundle t)
  obtain ⟨E,hr⟩ := exists_completeSectionsEquiv s t A B U V coverU coverV J
  refine ⟨E,?_⟩
  intro c x i a
  let z : Sec s A (U i) := sectionsOverFieldRestrict k s A (le_top : U i ≤ ⊤) x
  have step : sectionsOverFieldRestrict K t B (le_top : V i ≤ ⊤) (E (c ⊗ₜ[k] x)) =
      e i (c ⊗ₜ[k] z) := (hr c x i).trans (DFunLike.congr_fun (hp i) (c ⊗ₜ[k] z))
  let ev : Sec t B (V i) → Γ(Y,V i) := fun y => valueOnTriple t (V i) (hV i) y (fun q => φ i (a q))
  have restricted :
      ev (sectionsOverFieldRestrict K t B (le_top : V i ≤ ⊤) (E (c ⊗ₜ[k] x))) =
        ev (e i (c ⊗ₜ[k] z)) := congrArg ev step
  have mapped : ev (e i (c ⊗ₜ[k] z)) =
      openCoeffHom t (V i) c * φ i (valueOnTriple s (U i) (hU i) z a) := laws i c z a
  exact restricted.trans mapped

end FanoThreefolds.PanelE.PointProjAtlas.ChartGluing
