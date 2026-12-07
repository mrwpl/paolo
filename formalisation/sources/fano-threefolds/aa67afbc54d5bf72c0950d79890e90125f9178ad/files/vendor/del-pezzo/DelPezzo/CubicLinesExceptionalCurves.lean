import DelPezzo.CubicLinesClasses
import DelPezzo.CubicLinesEnumeration
import DelPezzo.CubicLinesPicard

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo.CubicLines

/-- Exactly 27 actual exceptional prime divisors on a del Pezzo surface of degree three. -/
theorem fin27_equiv_exceptionalPrimes {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (h3 : CanonicalSquareIs s 3) :
    letI : IsProjectiveVariety k s := hX.1
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    Nonempty (Fin 27 ≃ {P : MMP.Mori.PrimeDivisor X // MMP.Mori.IsMinusOneCurve s P}) := by
  letI : IsProjectiveVariety k s := hX.1
  letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
  letI : Smooth s := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 hX.2.1
  let b := surfacePicardForm s hX.2.2.le
  let ω := surfaceCanonicalClass s sm hX.2.2
  obtain ⟨e, pairing, canonical⟩ := cubicLines_picardCoordinates s hX ha h3
  let changeCoordinates : {v // ExceptionalNumbers v} ≃
      {D : Stacks.Picard.ofScheme X // b D D = -1 ∧ b ω D = -1} :=
    e.toEquiv.subtypeEquiv (fun v => by
      change ExceptionalNumbers v ↔
        surfacePicardForm s hX.2.2.le (e v) (e v) = -1 ∧
        surfacePicardForm s hX.2.2.le (surfaceCanonicalClass s sm hX.2.2) (e v) = -1
      rw [pairing, canonical]
      rfl)
  obtain ⟨numbers⟩ := fin27_equiv_exceptionalNumbers
  obtain ⟨classes⟩ := exceptionalPrime_equiv_picard s hX ha
  exact ⟨(numbers.trans changeCoordinates).trans classes.symm⟩

end DelPezzo.CubicLines
