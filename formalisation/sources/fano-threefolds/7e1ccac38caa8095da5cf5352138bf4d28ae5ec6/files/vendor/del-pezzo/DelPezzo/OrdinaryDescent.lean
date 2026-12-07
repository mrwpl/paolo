import DelPezzo.Contraction
import DelPezzo.OrdinaryBlowupSurface

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ResolutionOfSurfaces

universe u

namespace DelPezzo

/-- Intrinsic anticanonical ampleness pulls across an isomorphism over the given field. -/
theorem intrinsicAnticanonicalAmple_of_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (e : X ≅ Y) (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) : IntrinsicAnticanonicalAmple (e.hom ≫ s) := by
  let r := e.hom ≫ s
  have hX : IsSmoothProjectiveIntegralSurface r := smoothProjectiveIntegralSurface_of_iso e s hY
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hY.1
  letI : Smooth s := hY.2.1
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : AlgebraicGeometry.IsProjectiveVariety k r := hX.1
  letI : Smooth r := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field r)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace r
  apply (surface_anticanonical_iff_intrinsic r hX).1
  exact hasAmpleAnticanonicalDivisor_of_iso r s ((MMP.Mori.isSmoothScheme_iff r).2 hX.2.1)
    ((MMP.Mori.isSmoothScheme_iff s).2 hY.2.1) hX.2.2 hY.2.2 e rfl
    ((surface_anticanonical_iff_intrinsic s hY).2 ha)

private theorem nativeContraction_of_pointBlowdown {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hY : IsSmoothProjectiveIntegralSurface sY) {D : X.IdealSheafData} {π : X ⟶ Y}
    (hπ : IsPointBlowdown sX sY D π) : IsContractionOfExceptionalCurve D π := by
  letI : AlgebraicGeometry.IsProjectiveVariety k sY := hY.1
  letI : Smooth sY := hY.2.1
  obtain ⟨p, hp, _, _, ⟨e, he, hD⟩, _⟩ := hπ.2.2.2.2
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds Y)
  refine ⟨isNoetherian_of_locallyOfFiniteType sY, p, hp,
    (isRegular_of_smooth_over_field sY).isRegularLocalRing_stalk p,
    MMP.Mori.SurfaceAux.ringKrullDim_stalk_eq_two sY hY.1.toIsVariety hY.2.2 p hp,
    ?_, e, he⟩
  calc
    D = (exceptionalIdeal I).comap e.hom := hD
    _ = I.comap (e.hom ≫ blowUpToBase I) := (Scheme.IdealSheafData.comap_comp ..).symm
    _ = I.comap π := congrArg I.comap he

/-- If the actual point blowup is del Pezzo, the original smooth projective surface is
del Pezzo. Contracting its exceptional prime yields an ample target by the verified
contraction theorem. Uniqueness identifies that target with the original surface over k. -/
theorem intrinsicAnticanonicalAmple_of_pointBlowUp {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    (p : Y) (hp : IsClosed ({p} : Set Y)) (ha : IntrinsicAnticanonicalAmple (pointBlowUpToBase hp ≫ s)) :
    IntrinsicAnticanonicalAmple s := by
  let b := pointBlowUpToBase hp
  let r := b ≫ s
  have hB : IsSmoothProjectiveIntegralSurface r := smoothProjectiveIntegralSurface_pointBlowUp s hY p hp
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hY.1
  letI : Smooth s := hY.2.1
  letI : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType s
  letI : AlgebraicGeometry.IsProjectiveVariety k r := hB.1
  letI : Smooth r := hB.2.1
  letI : LocallyOfFiniteType r := hB.1.toIsVariety.toLocallyOfFiniteType
  letI : QuasiCompact r := hB.1.toIsVariety.toQuasiCompact
  letI : IsLocallyNoetherian (pointBlowUp hp) := LocallyOfFiniteType.isLocallyNoetherian r
  letI : IsNormal (pointBlowUp hp) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field r)
  letI : CompactSpace (pointBlowUp hp) := QuasiCompact.compactSpace_of_compactSpace r
  obtain ⟨_, _, _, _, _, _, E, hE, _, hminus⟩ :=
    MMP.Threefold.Resolution.isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve
      s hY.1.toIsVariety hY.2.2 hp
  have hcon : IsContractionOfExceptionalCurve E.idealSheaf b := by
    rw [hE]
    exact isContractionOfExceptionalCurve_blowUpToBase p hp
      ((isRegular_of_smooth_over_field s).isRegularLocalRing_stalk p)
      (MMP.Mori.SurfaceAux.ringKrullDim_stalk_eq_two s hY.1.toIsVariety hY.2.2 p hp)
  obtain ⟨Z, t, hZ, ampleZ, π, hπ, _⟩ :=
    contractionStatement_proved k (pointBlowUp hp) r hB
      ((surface_anticanonical_iff_intrinsic r hB).2 ha) E hminus
  obtain ⟨e, he, _⟩ := existsUnique_iso_of_isContractionOfExceptionalCurve hcon
    (nativeContraction_of_pointBlowdown hZ hπ)
  have hcomp : b ≫ e.hom ≫ t = r :=
    (Category.assoc b e.hom t).symm.trans ((congrArg (· ≫ t) he).trans hπ.1)
  have hover : e.hom ≫ t = s :=
    (existsUnique_comp_eq_of_isContractionOfExceptionalCurve E.idealSheaf b hcon r
      ⟨IsLocalRing.closedPoint k, fun _ => Subsingleton.elim _ _⟩).unique hcomp rfl
  exact hover ▸ intrinsicAnticanonicalAmple_of_iso e t hZ
    ((surface_anticanonical_iff_intrinsic t hZ).1 ampleZ)

/-- Anticanonical ampleness descends through an arbitrary sequence of actual
point blowups from its last surface, including a sequence of length zero. -/
theorem intrinsicAnticanonicalAmple_of_pointBlowupChain {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    {T : Set Y} {X : Scheme.{u}} {π : X ⟶ Y} (chain : PointBlowupChain Y T X π) :
    IntrinsicAnticanonicalAmple (π ≫ s) → IntrinsicAnticanonicalAmple s := by
  induction chain with
  | refl =>
    intro ha
    simpa only [Category.id_comp] using ha
  | @step W g hg p hp _ ih =>
    intro ha
    apply ih
    apply intrinsicAnticanonicalAmple_of_pointBlowUp (g ≫ s)
      (smoothProjectiveIntegralSurface_of_pointBlowupChain s hY hg) p hp
    simpa only [Category.assoc] using ha

/-- Descend ampleness along the supplied factorisation, transferring the hypothesis
through its isomorphism over Y. This applies directly to a suffix of a marked chain. -/
theorem intrinsicAnticanonicalAmple_of_factorsAsPointBlowups {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    {T : Set Y} {X : Scheme.{u}} {π : X ⟶ Y} (chain : FactorsAsPointBlowups Y T X π)
    (ha : IntrinsicAnticanonicalAmple (π ≫ s)) : IntrinsicAnticanonicalAmple s := by
  have hX := smoothProjectiveIntegralSurface_of_factorsAsPointBlowups s hY chain
  obtain ⟨W, g, hg, e, he⟩ := chain
  apply intrinsicAnticanonicalAmple_of_pointBlowupChain s hY hg
  have ht : e.inv ≫ π ≫ s = g ≫ s := by rw [← he, Category.assoc, Iso.inv_hom_id_assoc]
  exact ht ▸ intrinsicAnticanonicalAmple_of_iso e.symm (π ≫ s) hX ha

end DelPezzo
