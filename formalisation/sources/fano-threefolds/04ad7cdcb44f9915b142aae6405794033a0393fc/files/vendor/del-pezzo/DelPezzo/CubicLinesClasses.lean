import DelPezzo.ExceptionalClass

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo.CubicLines

/-- Sending an exceptional prime to its invertible divisorial sheaf identifies the
actual primes with the classes in the Picard group satisfying the two equations. -/
theorem exceptionalPrime_equiv_picard {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) :
    letI : IsProjectiveVariety k s := hX.1
    letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    let sm := (MMP.Mori.isSmoothScheme_iff s).2 hX.2.1
    let b := surfacePicardForm s hX.2.2.le
    let ω := surfaceCanonicalClass s sm hX.2.2
    Nonempty ({P : MMP.Mori.PrimeDivisor X // MMP.Mori.IsMinusOneCurve s P} ≃
      {D : Stacks.Picard.ofScheme X // b D D = -1 ∧ b ω D = -1}) := by
  letI : IsProjectiveVariety k s := hX.1
  letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
  letI : Smooth s := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 hX.2.1
  let b := surfacePicardForm s hX.2.2.le
  let ω := surfaceCanonicalClass s sm hX.2.2
  let cl (P : MMP.Mori.PrimeDivisor X) := surfaceDivisorClass s sm (Finsupp.single P 1)
  have criterion := exceptionalClassStatement_proved k X s hX
    ((surface_anticanonical_iff_intrinsic s hX).2 ha)
  let f (P : {P : MMP.Mori.PrimeDivisor X // MMP.Mori.IsMinusOneCurve s P}) :
      {D : Stacks.Picard.ofScheme X // b D D = -1 ∧ b ω D = -1} :=
    ⟨cl P.val, (criterion (cl P.val)).1.mp ⟨P.val, rfl, P.property⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro P Q eq
    have hc : cl P.val = cl Q.val := congrArg Subtype.val eq
    exact Subtype.ext ((criterion (cl Q.val)).2 Q.val P.val rfl Q.property hc)
  · intro D
    obtain ⟨P, hc, hP⟩ := (criterion D.val).1.mpr D.property
    exact ⟨⟨P, hP⟩, Subtype.ext hc⟩

end DelPezzo.CubicLines
