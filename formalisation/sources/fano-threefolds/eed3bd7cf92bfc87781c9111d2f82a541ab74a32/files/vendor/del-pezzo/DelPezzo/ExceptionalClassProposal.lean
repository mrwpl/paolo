import DelPezzo.MinimalDelPezzoPicardPair

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u
namespace DelPezzo

/-- The class of the actual invertible divisorial sheaf of an integral Weil divisor. -/
noncomputable def surfaceDivisorClass {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (sm : MMP.Mori.IsSmoothScheme s) (F : MMP.Mori.Divisor X) : Stacks.Picard.ofScheme X :=
  Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf F.divisorialSheaf
    (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm F).isInvertibleModule_divisorialSheaf

/-- The Picard class of the second exterior power of relative differentials over k. -/
noncomputable def surfaceCanonicalClass {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [MMP.Mori.IsVariety k s] [IsProper s]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (sm : MMP.Mori.IsSmoothScheme s) (hd : topologicalKrullDim X = 2) : Stacks.Picard.ofScheme X :=
  Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf (canonicalBundle s)
    (canonicalBundle_invertible s sm hd)

/-- Book Proposition 2.20. The class ranges over Pic(X), and any integral prime
representing the same class as a minus-one curve is that curve. -/
def ExceptionalClassStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (s : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface s),
    letI : IsProjectiveVariety k s := hX.1
    letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    let sm := (MMP.Mori.isSmoothScheme_iff s).2 hX.2.1
    let b := surfacePicardForm s hX.2.2.le
    let ω := surfaceCanonicalClass s sm hX.2.2
    let c := fun E : MMP.Mori.PrimeDivisor X => surfaceDivisorClass s sm (Finsupp.single E 1)
    HasAmpleAnticanonicalDivisor s → ∀ D : Stacks.Picard.ofScheme X,
      ((∃ E, c E = D ∧ MMP.Mori.IsMinusOneCurve s E) ↔ b D D = -1 ∧ b ω D = -1) ∧
      ∀ E F, c E = D → MMP.Mori.IsMinusOneCurve s E → c F = D → F = E

end DelPezzo
