import DelPezzo.MinimalReductionHodgeRank
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeWeil.KunnethReduction

open CategoryTheory AlgebraicGeometry
open Stacks.HodgeWeil

universe u

namespace DelPezzo.CastelnuovoSurface

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k]

/-- The underlying vector space of the bidegree (1,1) Hodge group. -/
abbrev HodgeOneOne {T : Scheme.{u}} (sT : T ⟶ Spec (.of k)) : Type u :=
  ↑(SheafOfModules.hodgeCohomologyComponent (formsAlgebras sT) 1 1)

/-- Pullback on H¹ of relative one-forms for a map over the ground field. -/
noncomputable abbrev hodgeOneOnePull {T S : Scheme.{u}} (g : T ⟶ S)
    (sS : S ⟶ Spec (.of k)) (sT : T ⟶ Spec (.of k)) (w : g ≫ sS = sT) :
    HodgeOneOne sS →ₗ[k] HodgeOneOne sT :=
  hodgeComponentPullbackOverField g sS sT (w.trans (Category.comp_id _).symm) 1 1

theorem hodgeOneOnePull_comp {T S U : Scheme.{u}} (π : S ⟶ U) (g : T ⟶ S)
    (sU : U ⟶ Spec (.of k)) (sS : S ⟶ Spec (.of k)) (sT : T ⟶ Spec (.of k))
    (wπ : π ≫ sU = sS) (wg : g ≫ sS = sT) (wc : (g ≫ π) ≫ sU = sT) (x : HodgeOneOne sU) :
    hodgeOneOnePull (g ≫ π) sU sT wc x =
      hodgeOneOnePull g sS sT wg (hodgeOneOnePull π sU sS wπ x) :=
  hodgeComponentPullbackOverField_comp π sU sS sT g
    (wπ.trans (Category.comp_id _).symm) (wg.trans (Category.comp_id _).symm)
    (wc.trans (Category.comp_id _).symm) 1 1 x

/-- Hodge classes whose pullback vanishes on every regular integral
Noetherian test scheme of dimension at most one, with its specified k-map. -/
noncomputable def curveTestKernel (A : CastelnuovoSurface k) : Submodule k (HodgeOneOne A.s) where
  carrier := {x | ∀ (T : Scheme.{u}), IsNoetherian T → IsIntegral T →
    topologicalKrullDim T ≤ 1 → IsRegular T →
    ∀ (sT : T ⟶ Spec (.of k)) (g : T ⟶ A.X) (wg : g ≫ A.s = sT),
      hodgeOneOnePull g A.s sT wg x = 0}
  zero_mem' := by
    intro T hn hi hd hr sT g wg
    exact map_zero _
  add_mem' := by
    intro x y hx hy T hn hi hd hr sT g wg
    rw [map_add, hx T hn hi hd hr sT g wg, hy T hn hi hd hr sT g wg, add_zero]
  smul_mem' := by
    intro a x hx T hn hi hd hr sT g wg
    rw [map_smul, hx T hn hi hd hr sT g wg, smul_zero]

abbrev CurveTestedHodge (A : CastelnuovoSurface k) := HodgeOneOne A.s ⧸ A.curveTestKernel

/-- The dimension of H¹(Ω¹) modulo the classes undetected by all curve tests. -/
noncomputable def curveTestedHodgeRank (A : CastelnuovoSurface k) : ℕ :=
  Module.finrank k A.CurveTestedHodge

/-- Composing tests with π makes pullback descend to the two quotients. -/
noncomputable def curveTestedHodgePullback (A B : CastelnuovoSurface k) (π : A.X ⟶ B.X)
    (wπ : π ≫ B.s = A.s) : B.CurveTestedHodge →ₗ[k] A.CurveTestedHodge :=
  B.curveTestKernel.mapQ A.curveTestKernel (hodgeOneOnePull π B.s A.s wπ) (by
    intro x hx
    change hodgeOneOnePull π B.s A.s wπ x ∈ A.curveTestKernel
    intro T hn hi hd hr sT g wg
    have wc : (g ≫ π) ≫ B.s = sT := by rw [Category.assoc, wπ, wg]
    exact (hodgeOneOnePull_comp π g B.s A.s sT wπ wg wc x).symm.trans
      (hx T hn hi hd hr sT (g ≫ π) wc))

/-- If every target test lifts through π,
vanishing of the pulled-back tests detects vanishing of the original tests. -/
theorem curveTestedHodgePullback_injective_of_lifts (A B : CastelnuovoSurface k)
    (π : A.X ⟶ B.X) (wπ : π ≫ B.s = A.s)
    (hlift : ∀ (T : Scheme.{u}) [IsNoetherian T] [IsIntegral T],
      topologicalKrullDim T ≤ 1 → IsRegular T → ∀ f : T ⟶ B.X,
        ∃ g : T ⟶ A.X, g ≫ π = f) :
    Function.Injective (curveTestedHodgePullback A B π wπ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  obtain ⟨x, rfl⟩ := B.curveTestKernel.mkQ_surjective v
  have hx : hodgeOneOnePull π B.s A.s wπ x ∈ A.curveTestKernel :=
    (Submodule.Quotient.mk_eq_zero A.curveTestKernel).mp hv
  apply (Submodule.Quotient.mk_eq_zero B.curveTestKernel).mpr
  intro T hn hi hd hr sT f wf
  obtain ⟨g, rfl⟩ := @hlift T hn hi hd hr f
  have wg : g ≫ A.s = sT := by rwa [← wπ, ← Category.assoc]
  exact (hodgeOneOnePull_comp π g B.s A.s sT wπ wg wf x).trans
    (hx T hn hi hd hr sT g wg)

/-- A single regular curve distinguishing a source class from every
pullback still distinguishes their images in the quotient. -/
theorem curveTestedHodgePullback_not_surjective_of_restriction (A B : CastelnuovoSurface k)
    (π : A.X ⟶ B.X) (wπ : π ≫ B.s = A.s)
    (T : Scheme.{u}) (hn : IsNoetherian T) (hi : IsIntegral T)
    (hd : topologicalKrullDim T ≤ 1) (hr : IsRegular T)
    (sT : T ⟶ Spec (.of k)) (g : T ⟶ A.X) (wg : g ≫ A.s = sT)
    (e : HodgeOneOne A.s) (he : hodgeOneOnePull g A.s sT wg e ≠ 0)
    (hz : ∀ x : HodgeOneOne B.s, hodgeOneOnePull g A.s sT wg
      (hodgeOneOnePull π B.s A.s wπ x) = 0) :
    ¬ Function.Surjective (curveTestedHodgePullback A B π wπ) := by
  intro hsurj
  obtain ⟨v, hv⟩ := hsurj (A.curveTestKernel.mkQ e)
  obtain ⟨x, rfl⟩ := B.curveTestKernel.mkQ_surjective v
  have hx : hodgeOneOnePull π B.s A.s wπ x - e ∈ A.curveTestKernel :=
    (Submodule.Quotient.eq A.curveTestKernel).mp hv
  have htest := hx T hn hi hd hr sT g wg
  rw [map_sub, hz x, zero_sub, neg_eq_zero] at htest
  exact he htest

/-- The finite-dimensional quotient has strictly smaller dimension on the
target whenever the induced pullback is injective and misses a class. -/
theorem curveTestedHodgeRank_lt_of_pullback (A B : CastelnuovoSurface k)
    (π : A.X ⟶ B.X) (wπ : π ≫ B.s = A.s)
    (hinj : Function.Injective (curveTestedHodgePullback A B π wπ))
    (hmiss : ¬ Function.Surjective (curveTestedHodgePullback A B π wπ)) :
    B.curveTestedHodgeRank < A.curveTestedHodgeRank := by
  let _ : FiniteDimensional k (HodgeOneOne A.s) := A.finiteDimensional_hodgeOneOne
  let _ : FiniteDimensional k (HodgeOneOne B.s) := B.finiteDimensional_hodgeOneOne
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  apply lt_of_le_of_ne hle
  intro he
  exact hmiss ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj)

end DelPezzo.CastelnuovoSurface
