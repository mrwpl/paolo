import RationalCurves.GenericSubbundle
import RationalCurves.DirectedImage

/-! The projectivization supplies the curve through the prescribed point
and the genuine tangent property on its regular affine chart. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200

open AffinePoint Extension
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ}

namespace Data.Chart
variable (A : d.Chart n r)

namespace Parametrization
variable {A} (T : A.Parametrization)
variable [IsProper (overField K X)]

theorem tangent (hc : CharZero K ∨ IsIso i) : TangentAtGeneric i T.curve := by
  have hs : A.target ≤ Pfaffian.regular i :=
    (Pfaffian.split_le A.split).trans (le_iSup (Pfaffian.splitOpen i) r)
  have hg : genericPoint T.curve.carrier ∈ T.openCurve :=
    ((genericPoint_spec T.curve.carrier).mem_open_set_iff T.openCurve.isOpen).mpr
      ⟨T.toOpen (T.o (⊥ : PrimeSpectrum K)),trivial,T.inside (show T.o (⊥ : PrimeSpectrum K) ∈ ⊤ from trivial)⟩
  exact ⟨A.target,A.target_affine,hs,hg,T.visible_direction,T.intrinsic_direction hc⟩

end Parametrization

theorem through_directed [IsProper (overField K X)]
    (hc : CharZero K ∨ IsIso i) (b : ℕ) (x : X) (h : A.Through b x) :
    DirectedThrough i x := by
  obtain ⟨T,_,hr,hx⟩ := A.through_rational b x h
  exact ⟨T.curve,hr,T.tangent hc,hx⟩

end Data.Chart
end
end RationalCurves.Cone
