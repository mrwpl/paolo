import RationalCurves.JetAlgebra.GlobalConeCoefficients
import RationalCurves.JetAlgebra.GeneratedPowers

/-! Product-power pieces of the actual high and radial generator maps.
The high family uses q>b and the radial family q≤b, with the manuscript's
positive weights q. These are coherent image sheaves inside the actual
global R_m. Their affine ideal-power dictionary and the double-filtration
factor construction remain to be proved. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

abbrev highLabels (k b : ℕ) :=
  {x : Fin k × Fin ((fullJetData X).N+1) // b < x.1.val+1}

abbrev radialLabels (k b : ℕ) :=
  {x : Fin k × (Fin ((fullJetData X).N+1) × Fin ((fullJetData X).N+1)) // x.1.val+1 ≤ b}

def fullHighFamily (k b : ℕ) : HomogeneousFamily (fullJetAlgebra X C f k) (highLabels X k b) where
  weight i := i.1.1.val+1
  source _ := dual (fullCurveLine X C f)
  arrow i := fullCoefficientMap X C f k i.1.1 i.1.2

def fullRadialFamily (k b : ℕ) : HomogeneousFamily (fullJetAlgebra X C f k) (radialLabels X k b) where
  weight i := i.1.1.val+1
  source _ := dual (fullCurveLine X C f) ⊗ dual (fullCurveLine X C f)
  arrow i := fullRadialMap X C f k i.1.1 i.1.2.1 i.1.2.2

theorem fullCurveDual_quasicoherent : (dual (fullCurveLine X C f)).IsQuasicoherent :=
  (isCoherent_of_isLocallyFree (dual (fullCurveLine X C f))).quasicoherent

theorem fullHighFamily_source_quasicoherent (k b : ℕ) (i : highLabels X k b) :
    ((fullHighFamily X C f k b).source i).IsQuasicoherent :=
  fullCurveDual_quasicoherent X C f

theorem fullRadialFamily_source_quasicoherent (k b : ℕ) (i : radialLabels X k b) :
    ((fullRadialFamily X C f k b).source i).IsQuasicoherent :=
  tensorObj_isQuasicoherent _ _ (fullCurveDual_quasicoherent X C f) (fullCurveDual_quasicoherent X C f)

abbrev fullHighPower (k b p m : ℕ) := (fullHighFamily X C f k b).power p m
abbrev fullRadialPower (k b p m : ℕ) := (fullRadialFamily X C f k b).power p m

theorem fullHighPower_mono (k b p m : ℕ) : Mono (fullHighPower X C f k b p m).2 :=
  (fullHighFamily X C f k b).power_mono p m

theorem fullRadialPower_mono (k b p m : ℕ) : Mono (fullRadialPower X C f k b p m).2 :=
  (fullRadialFamily X C f k b).power_mono p m

instance fullHighPower_coherent (k b p m : ℕ) : (fullHighPower X C f k b p m).1.IsCoherent :=
  (fullHighFamily X C f k b).power_coherent (fullHighFamily_source_quasicoherent X C f k b) p m

instance fullRadialPower_coherent (k b p m : ℕ) : (fullRadialPower X C f k b p m).1.IsCoherent :=
  (fullRadialFamily X C f k b).power_coherent (fullRadialFamily_source_quasicoherent X C f k b) p m

theorem fullHighPower_cutoff (k b p m : ℕ) (h : m < p*(b+1)) :
    IsZero (fullHighPower X C f k b p m).1 :=
  (fullHighFamily X C f k b).power_isZero_of_weight (b+1) (fun i => Nat.succ_le_of_lt i.2) p m h

theorem fullRadialPower_cutoff (k b p m : ℕ) (h : m < p) :
    IsZero (fullRadialPower X C f k b p m).1 := by
  exact (fullRadialFamily X C f k b).power_isZero_of_weight 1
    (fun i => Nat.succ_le_succ (Nat.zero_le _)) p m (by simpa only [Nat.mul_one] using h)

end
end RationalCurves.JetAlgebra
