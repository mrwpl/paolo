import Negativity.NegativityBirationalPrincipalHeight
import Negativity.NegativityReductionAffineCenter
import Negativity.DegreeAffineHeightOne
import Negativity.AffinePointUnitCriterion

/-! A nonzero function vanishing at a point of an integral locally
Noetherian affine chart has a codimension-one zero through that point.
This is the scheme-level principal-ideal-theorem input for a strict
transform of the base divisor. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem exists_codim_one_base_zero_specializing_to
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : X) (hxU : x ∈ U)
    (g : Γ(X, U)) (hg0 : g ≠ 0)
    (hgv : ¬ IsUnit (X.presheaf.germ U x hxU g)) :
    ∃ z : X, ∃ hzU : z ∈ U,
      coheight z = 1 ∧ x ∈ closure ({z} : Set X) ∧
      ¬ IsUnit (X.presheaf.germ U z hzU g) := by
  let R := Γ(X, U)
  letI : IsDomain R := IsIntegral.component_integral U
  letI : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let m : Ideal R := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  letI : m.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
  have hgm : g ∈ m :=
    (mem_affinePointPrime_iff_not_isUnit_germ X U hU ⟨x, hxU⟩ g).mpr hgv
  obtain ⟨p, hp, hheight, hgp, hpm⟩ :=
    exists_height_one_prime_between_principal_and_center m g hg0 hgm
  let q : Spec Γ(X, U) := ⟨p, hp⟩
  let z : X := hU.fromSpec q
  have hzU : z ∈ U := by
    change (hU.isoSpec.inv q).1 ∈ U
    exact (hU.isoSpec.inv q).2
  have hprime : hU.primeIdealOf ⟨z, hzU⟩ = q := by
    have heq : (⟨z, hzU⟩ : U.toScheme) = hU.isoSpec.inv q :=
      Subtype.ext rfl
    rw [heq]
    change hU.isoSpec.hom (hU.isoSpec.inv q) = q
    simpa using congrArg
      (fun g : Spec Γ(X, U) ⟶ Spec Γ(X, U) => g.base q)
      hU.isoSpec.inv_hom_id
  have hzheight : coheight z = 1 := by
    have h := affineOpen_primeIdealOf_height_eq_coheight U hU z hzU
    rw [hprime] at h
    exact h.symm.trans hheight
  have hspecPrime : hU.primeIdealOf ⟨z, hzU⟩ ⤳
      hU.primeIdealOf ⟨x, hxU⟩ := by
    apply (PrimeSpectrum.le_iff_specializes _ _).mp
    rw [hprime]
    exact hpm
  have hspecU : (⟨z, hzU⟩ : U.toScheme) ⤳ ⟨x, hxU⟩ :=
    hU.isoSpec.hom.isOpenEmbedding.isInducing.specializes_iff.mp hspecPrime
  have hspecX : z ⤳ x := hspecU.map U.ι.continuous
  have hzero : ¬ IsUnit (X.presheaf.germ U z hzU g) := by
    apply (mem_affinePointPrime_iff_not_isUnit_germ X U hU ⟨z, hzU⟩ g).mp
    rw [hprime]
    exact hgp
  exact ⟨z, hzU, hzheight, hspecX.mem_closure, hzero⟩

end Negativity
