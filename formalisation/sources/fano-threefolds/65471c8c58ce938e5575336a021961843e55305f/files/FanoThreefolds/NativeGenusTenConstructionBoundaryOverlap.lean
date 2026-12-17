import FanoThreefolds.PanelEPointProjAtlas
import Mathlib.RingTheory.Localization.Away.Basic

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen overlap_localizations)
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
attribute [local instance] MvPolynomial.gradedAlgebra

/-- If the prime element used for the overlap does not divide the boundary
equation, it is a non-zero-divisor modulo that equation. -/
theorem regular_mod_boundary {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    (φ : A →+* B) (surj : Function.Surjective φ)
    {p c : A} (ker : RingHom.ker φ = Ideal.span {p}) (hc : Prime c) (nd : ¬ c ∣ p) :
    φ c ∈ nonZeroDivisors B := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro z hz
  obtain ⟨a, rfl⟩ := surj z
  have mem : c * a ∈ RingHom.ker φ := RingHom.mem_ker.mpr ((map_mul φ c a).trans hz)
  rw [ker, Ideal.mem_span_singleton] at mem
  obtain ⟨b, hb⟩ := mem
  have div : c ∣ p * b := ⟨a, hb.symm⟩
  obtain ⟨d, rfl⟩ := (hc.dvd_or_dvd div).resolve_left nd
  apply RingHom.mem_ker.mp
  rw [ker, Ideal.mem_span_singleton]
  exact ⟨d, mul_left_cancel₀ hc.ne_zero (hb.trans (mul_left_comm p c d))⟩

/-- The coordinate ring of the first chart embeds in the overlap, which is
a nonzero localization of the domain on the second chart. -/
theorem domain_from_overlap {k : Type u} [Field k] {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]
    (a b : Fin 14) (dom : IsDomain Γ(Y, subschemeChart j b))
    (x : Y) (hx : x ∈ subschemeChart j a ⊓ subschemeChart j b)
    (reg : coordRatio j a b ∈ nonZeroDivisors Γ(Y, subschemeChart j a)) :
    IsDomain Γ(Y, subschemeChart j a) := by
  let U := subschemeChart j a
  let V := subschemeChart j b
  let W := U ⊓ V
  have nz : coordRatio j b a ≠ 0 := by
    intro h
    have hit : x ∈ Y.basicOpen (coordRatio j b a) := by
      rw [← overlap_eq_basicOpen, inf_comm]
      exact hx
    rw [h, Scheme.basicOpen_zero] at hit
    exact hit.elim
  have overlap : IsDomain Γ(Y, W) := by
    letI : IsDomain Γ(Y, V) := dom
    letI : Algebra Γ(Y, V) Γ(Y, W) :=
      (Y.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op).hom.toAlgebra
    letI : IsLocalization.Away (coordRatio j b a) Γ(Y, W) := (overlap_localizations j a b).2
    exact IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  letI : IsDomain Γ(Y, W) := overlap
  letI : Algebra Γ(Y, U) Γ(Y, W) :=
    (Y.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op).hom.toAlgebra
  letI : IsLocalization.Away (coordRatio j a b) Γ(Y, W) := (overlap_localizations j a b).1
  exact Function.Injective.isDomain (algebraMap Γ(Y, U) Γ(Y, W))
    (IsLocalization.injective _ (Submonoid.powers_le.mpr reg))

end FanoThreefolds.PanelE.GenusTen.Adjoint
