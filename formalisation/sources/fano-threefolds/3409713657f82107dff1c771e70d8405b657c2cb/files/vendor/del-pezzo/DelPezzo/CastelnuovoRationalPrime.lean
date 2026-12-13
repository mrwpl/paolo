import DelPezzo.CanonicalNegative
import DelPezzo.PluricanonicalVanishing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)

/-- On an integral prime, arithmetic adjunction detects an actual isomorphism with the
projective line over the original field. The prime need not be assumed smooth. -/
theorem prime_adjunction_projectiveLine_iff (K : Divisor A.X) (hK : A.IsCanonical K)
    (C : MMP.Mori.PrimeDivisor A.X) :
    let d := A.primeDegree K C + A.primeDegree (Finsupp.single C 1) C
    (d < 0 ↔ d = -2) ∧ (d = -2 ↔ MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let E : Divisor A.X := Finsupp.single C 1
  let d := A.primeDegree K C + A.primeDegree E C
  change (d < 0 ↔ d = -2) ∧ (d = -2 ↔ MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf)
  have hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  have hC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    A.surface.1.toIsVariety A.surface.2.2 C
  letI : IsIntegral C.idealSheaf.subscheme := hC.1
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (C.idealSheaf.subschemeι ≫ A.s)
  have num (D : Divisor A.X) : MMP.Mori.IsIntersectionNumber A.s (Divisor.toQDivisor D)
      C.idealSheaf (A.primeDegree D C : ℚ) :=
    (isIntersectionNumber_iff_integerDegree A.s C.idealSheaf hC.2.le D
      (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D) _).2 rfl
  obtain ⟨hadj, hpa, hpaiff⟩ := (MMP.Mori.intersectionNumber_projection_and_surface_curve k).2.1
    A.s hsm A.surface.2.2 K hK C
  rw [map_add] at hadj
  have hr := (MMP.Flips.isIntersectionNumber_add (num K) (num E)).unique hadj
  have hnum : d = 2 * MMP.Mori.arithmeticGenus (C.idealSheaf.subschemeι ≫ A.s) - 2 := by
    dsimp only [d]
    exact_mod_cast hr
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    obtain ⟨e, he⟩ := hpaiff.mp (by omega)
    exact ⟨⟨hC, inferInstance, e.hom, he, inferInstance,
      MMP.Mori.isBirationalMorphism_of_isIso e.hom⟩, e, he⟩
  · intro h
    have hg := hpaiff.mpr h.2
    omega

/-- A canonical-negative prime of square zero is a smooth projective line of
anticanonical degree two, with the isomorphism taken over k. -/
theorem smoothRationalCurve_of_canonical_negative_self_zero (K : Divisor A.X)
    (hK : A.IsCanonical K) (C : MMP.Mori.PrimeDivisor A.X) (hk : A.primeDegree K C < 0)
    (hs : A.primeDegree (Finsupp.single C 1) C = 0) :
    A.primeDegree K C = -2 ∧ MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf := by
  obtain ⟨hneg, hiso⟩ := A.prime_adjunction_projectiveLine_iff K hK C
  have h := hneg.mp (by omega)
  exact ⟨by omega, hiso.mp h⟩

end DelPezzo.CastelnuovoSurface
