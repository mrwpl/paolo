import RationalCurves.SquareZeroChart
import Mathlib.Algebra.MvPolynomial.Basic

/-! The actual coordinate morphism is formally étale from smoothness
and an ordinary differential basis. The test algebra need not be reduced. -/

open Module KaehlerDifferential MvPolynomial
open scoped KaehlerDifferential
universe u
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type} [Algebra (MvPolynomial ι R) A] [IsScalarTower R (MvPolynomial ι R) A]

theorem formallyEtale [Algebra.FormallySmooth R A]
    (b : Basis ι A Ω[A⁄R])
    (hb : ∀ j, b j = D R A (algebraMap (MvPolynomial ι R) A (X j))) :
    Algebra.FormallyEtale (MvPolynomial ι R) A := by
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro B hB hP I sq
  let P := MvPolynomial ι R
  letI := ((algebraMap P B).comp (algebraMap R P)).toAlgebra
  haveI : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq' rfl
  let t (j : ι) := algebraMap P A (X j)
  constructor
  · intro f g e
    have he : (Ideal.Quotient.mkₐ R I).comp (f.restrictScalars R) =
        (Ideal.Quotient.mkₐ R I).comp (g.restrictScalars R) :=
      AlgHom.ext fun x => AlgHom.congr_fun e x
    have H := unique_lift t b hb I sq _ _ he (fun j =>
      (f.commutes _).trans (g.commutes _).symm)
    exact AlgHom.ext fun x => AlgHom.congr_fun H x
  · intro g
    obtain ⟨f,e⟩ := Algebra.FormallySmooth.comp_surjective R A I sq (g.restrictScalars R)
    let x (j : ι) := algebraMap P B (X j)
    have hx (j : ι) : Ideal.Quotient.mk I (x j) = Ideal.Quotient.mk I (f (t j)) := by
      exact (g.commutes (X j)).symm.trans (AlgHom.congr_fun e (t j)).symm
    obtain ⟨h,hh,ht⟩ := prescribe t b hb I sq f x hx
    have hc : h.comp (IsScalarTower.toAlgHom R P A) = IsScalarTower.toAlgHom R P B :=
      MvPolynomial.algHom_ext fun j => ht j
    exact ⟨{h.toRingHom with commutes' := fun p => AlgHom.congr_fun hc p},
      AlgHom.ext fun z => AlgHom.congr_fun (hh.trans e) z⟩

end
end RationalCurves.EtaleChart
