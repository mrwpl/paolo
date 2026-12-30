import RationalCurves.EveryPoint.OmegaTest
import Mathlib.RingTheory.Etale.Kaehler

/-! A regular form has regular values on vector fields in a DVR.
Its value on a tangent lift reduces to the value of the restricted form. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open KaehlerDifferential
variable {K R L F : Type u} [Field K] [CommRing R] [IsDomain R] [Field L] [Field F]
    [Algebra K R] [Algebra K L] [Algebra K F] [Algebra R F] [IsScalarTower K R F]

theorem extend_fraction_derivation [IsFractionRing R F] (d : Derivation K R R) :
    ∃ D' : Derivation K F F, ∀ a,
      D' (algebraMap R F a) = algebraMap R F (d a) := by
  have : Algebra.FormallyEtale R F :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors R)
  let l := (KaehlerDifferential.isBaseChange_of_formallyEtale K R F).lift
    ((Algebra.linearMap R F).comp d.liftKaehlerDifferential)
  refine ⟨l.compDer (KaehlerDifferential.D K F),fun a => ?_⟩
  change l (KaehlerDifferential.D K F (algebraMap R F a)) = _
  rw [← KaehlerDifferential.map_D K K R F]
  unfold l
  rw [IsBaseChange.lift_eq,LinearMap.comp_apply,Derivation.liftKaehlerDifferential_comp_D]
  rfl

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] {U : X.Opens}

theorem paired_values (hu : IsAffineOpen U) (g : Γ(X,U) →+* R)
    (j : R →+* F) (q : R →+* L) (t : Derivation K R R)
    (D : Derivation K F F) (d : Derivation K L L)
    (hD : ∀ x, D (j x) = j (t x)) (hd : ∀ x, q (t x) = d (q x))
    (a : Γ(Omega (overField K X),U) →ₛₗ[j.comp g] F)
    (b : Γ(Omega (overField K X),U) →ₛₗ[q.comp g] L)
    (ha : Eval _ D a) (hb : Eval _ d b)
    (w : Γ(Omega (overField K X),U)) :
    ∃ r : R, a w = j r ∧ b w = q r := by
  have hw : w ∈ Submodule.span Γ(X,U) (Set.range (Tangent.d (overField K X) (U := U))) := by
    rw [EtaleChart.differential_span (overField K X) (A := ⊤) le_top (isAffineOpen_top _) hu]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,rfl⟩ := hv
    exact ⟨t (g x),(ha x).trans (hD _),(hb x).trans (hd _).symm⟩
  | zero => exact ⟨0,by rw [map_zero,map_zero],by rw [map_zero,map_zero]⟩
  | add x y _ _ ix iy =>
    obtain ⟨r,hr,hr'⟩ := ix
    obtain ⟨s,hs,hs'⟩ := iy
    exact ⟨r+s,by rw [map_add,hr,hs,map_add],by rw [map_add,hr',hs',map_add]⟩
  | smul c v _ ih =>
    obtain ⟨r,hr,hr'⟩ := ih
    exact ⟨g c * r,by rw [map_smulₛₗ,hr,map_mul]; rfl,by rw [map_smulₛₗ,hr',map_mul]; rfl⟩

end EveryPoint
end
end RationalCurves
