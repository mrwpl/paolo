import Negativity.PushforwardSemanticCodimOneQuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Proper birational maps to a normal target have finite fibers over
codimension-one points. The actual local-ring isomorphisms make each
fiber point isolated; properness supplies compactness. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

private theorem isOpen_singleton_fiber_transport
    {Y X : Scheme.{u}} (f : Y ⟶ X) {x x' : X}
    (h : x = x') (z : f.fiber x) (hz : IsOpen {z}) :
    IsOpen {h ▸ z} := by
  cases h
  exact hz

private theorem fiberι_transport
    {Y X : Scheme.{u}} (f : Y ⟶ X) {x x' : X}
    (h : x = x') (z : f.fiber x) :
    f.fiberι x' (h ▸ z) = f.fiberι x z := by
  cases h
  rfl

theorem birationalMorphism_codimOne_finiteFiber
    {Y X : Scheme.{u}} [IsIntegral Y] [IsIntegral X]
    [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (x : X) (hx : coheight x = 1) :
    (f ⁻¹' {x}).Finite := by
  have hdiscrete : DiscreteTopology (f.fiber x) :=
    discreteTopology_iff_isOpen_singleton.mpr fun z => by
      let y : Y := f.fiberι x z
      have hy : f y = x := (f.fiberHomeo x z).2
      have hq : f.QuasiFiniteAt y :=
        birationalMorphism_codimOne_quasiFiniteAt hnormal f hf y (hy ▸ hx)
      have hopen := Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hq
      have hopen' : IsOpen {hy ▸ f.asFiber y} :=
        isOpen_singleton_fiber_transport f hy _ hopen
      have heq : hy ▸ f.asFiber y = z := by
        apply (f.fiberι x).isEmbedding.injective
        calc
          f.fiberι x (hy ▸ f.asFiber y) = f.fiberι (f y) (f.asFiber y) :=
            fiberι_transport f hy _
          _ = y := f.fiberι_asFiber y
          _ = f.fiberι x z := rfl
      simpa [heq] using hopen'
  letI : DiscreteTopology (f.fiber x) := hdiscrete
  haveI : Finite (f.fiber x) :=
    Finite.of_finite_univ isCompact_univ.finite_of_discrete
  exact (f.fiberHomeo x).finite_iff.mp inferInstance

end Negativity
