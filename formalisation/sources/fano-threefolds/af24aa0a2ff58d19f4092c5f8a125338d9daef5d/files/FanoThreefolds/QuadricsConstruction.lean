import FanoThreefolds.QuadricsSuppliedNumerics
import FanoThreefolds.CubicIndex
import FanoThreefolds.QuadricsSuppliedPicard

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (schemeTensor schemeTensorPower)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- The restricted hyperplane realizes the maximal positive tensor-root exponent
of the anticanonical bundle. The bound follows independently of Picard generation. -/
theorem quadrics_supplied_index {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (ideal : j.ker = quadricIdeal k F ⊔ quadricIdeal k G) (smooth : Smooth (j ≫ projToSpecCoeff k 5)) :
    let H := quadricsTwist j 1
    let A := sheafDual (canonicalBundle (j ≫ projToSpecCoeff k 5))
    ∃ hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
      Nonempty (A ≅ schemeTensorPower X H hH 2) ∧
      ∀ r : ℤ, 0 < r → ∀ (L : X.Modules)
        (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
        Nonempty (A ≅ schemeTensorPower X L i r) → r ≤ 2 := by
  intro H A
  let s := j ≫ projToSpecCoeff k 5
  obtain ⟨hd,hp,invH,_,invA,_,square,_,_,_,vol⟩ := quadrics_supplied_polarization_cubes j F G reg ideal smooth
  letI : IsProper s := hp
  letI : Stacks.Ample.IsInvertibleModule X A := invA
  have hH := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf H).2 invH
  have hA := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf A).2 invA
  have twice : X.picardClass A hA = (2 : ℤ) • X.picardClass H hH := calc
    X.picardClass A hA = X.picardClass (schemeTensor X H H)
        (Stacks.SheafOfModules.isInvertible_schemeTensor X H H hH hH) :=
      (X.picardClass_eq_iff A _ hA _).2 square
    _ = X.picardClass H hH + X.picardClass H hH := Stacks.SheafOfModules.picardClass_schemeTensor X H H hH hH
    _ = (2 : ℤ) • X.picardClass H hH := (two_zsmul _).symm
  refine ⟨hH, (tensorPowerIso_iff_picardClass_eq_zsmul A H hA hH 2).2 twice, ?_⟩
  intro r _ L hL root
  letI : Stacks.Ample.IsInvertibleModule X L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf L).1 hL
  have multiple := (tensorPowerIso_iff_picardClass_eq_zsmul A L hA hL r).1 root
  have divides : r ^ 3 ∣ (32 : ℤ) :=
    ⟨selfIntersectionNumber k s (𝟙 X) 3 hd.le L,
      vol.symm.trans (cube_of_picardClass_eq_zsmul s hd.le A L r multiple)⟩
  have upper := Int.le_of_dvd (by decide : 0 < (32 : ℤ)) divides
  by_contra h
  by_cases eq : r = 3
  · exact (by decide : ¬ (3 : ℤ) ^ 3 ∣ 32) (eq ▸ divides)
  · have hr : (4 : ℤ) ≤ r := by omega
    exact (by decide : ¬ (4 : ℤ) ^ 3 ≤ 32)
      ((pow_le_pow_left₀ (by decide : 0 ≤ (4 : ℤ)) hr 3).trans upper)

end FanoThreefolds

end

section

namespace FanoThreefolds

universe u

/-- Geometry, polarisation, numerical and Picard invariants for the supplied
smooth complete intersection of two quadrics over its coefficient field. -/
theorem smoothTwoQuadricsStatement_proved : SmoothTwoQuadricsStatement.{u} := by
  intro k _ _ _ X j _ F G regular ideal smooth
  obtain ⟨variety, integral, _⟩ := quadrics_supplied_geometry j F G regular ideal smooth
  obtain ⟨dim, proper, invH, invω, invA, canonical, square, ampleH, ampleA, cube, volume⟩ :=
    quadrics_supplied_polarization_cubes j F G regular ideal smooth
  obtain ⟨h, root, maximal⟩ := quadrics_supplied_index j F G regular ideal smooth
  obtain ⟨pic, rho⟩ := quadrics_supplied_picard j F G regular ideal smooth h
  exact ⟨variety, smooth, integral, dim, proper, invH, invω, invA, canonical, square,
    ampleH, ampleA, cube, volume, h, pic, rho, root, maximal⟩

end FanoThreefolds

end
