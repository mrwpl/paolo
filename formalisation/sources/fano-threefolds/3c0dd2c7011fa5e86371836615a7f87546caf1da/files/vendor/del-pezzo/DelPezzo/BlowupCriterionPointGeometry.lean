import DelPezzo.OrdinaryCurveTransform
import MMP.AlgebraicGeometry.MMP.Threefold.Canonical

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (biregularLocus inverseTransformPrimeDivisor)
open MMP.Threefold.Resolution
open Stacks.ResolutionOfSurfaces (pointBlowUp pointBlowUpToBase)

universe u

namespace DelPezzo.BlowupCriterion

/-- The two library multiplicities use the order of the same ideal in the stalk. -/
theorem primeMultiplicity_eq_multAt {X : Scheme.{u}} (P : MMP.Mori.PrimeDivisor X) (p : X) :
    P.multiplicityAt p = MMP.Resolution.multAt P.idealSheaf p := by
  simp only [MMP.Mori.PrimeDivisor.multiplicityAt, MMP.Resolution.multAt, MMP.Resolution.idealOrder,
    Scheme.IdealSheafData.stalkIdeal_eq_stalk]

/-- The order of an integral divisor on a smooth surface is finite at every point. -/
theorem primeMultiplicity_ne_top {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (h : IsSmoothProjectiveIntegralSurface s)
    (P : MMP.Mori.PrimeDivisor X) (x : X) : P.multiplicityAt x ≠ ⊤ := by
  letI : AlgebraicGeometry.IsProjectiveVariety k s := h.1
  letI : Smooth s := h.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  exact multiplicityAt_ne_top P (isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme
    ((MMP.Mori.isSmoothScheme_iff s).2 h.2.1) P) x

/-- Passing from an open prime divisor to its closure preserves its local multiplicity. -/
theorem multiplicityAt_openPrime {V X : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j]
    (P : MMP.Mori.PrimeDivisor V) (v : V) :
    P.multiplicityAt v =
      MMP.Mori.PrimeDivisor.multiplicityAt (OpenWeilRestriction.primeDivisorMap j P) (j v) := by
  rw [primeMultiplicity_eq_multAt, primeMultiplicity_eq_multAt]
  unfold MMP.Resolution.multAt
  rw [← MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap j P,
    MMP.Threefold.Mori.OpenRestriction.stalk_comap_eq_map]
  letI : IsIso (j.stalkMap v) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion j›).2 v
  let e := (asIso (j.stalkMap v)).commRingCatIsoToRingEquiv
  exact idealOrder_map_ringEquiv e _

/-- For corresponding generic points, the two local orders agree everywhere above an
open over which the morphism is an isomorphism. The prime may be singular at the point. -/
theorem multiplicityAt_of_isIso_restrict {W X : Scheme.{u}} (g : W ⟶ X) (U : X.Opens)
    (hi : IsIso (g ∣_ U)) (P : MMP.Mori.PrimeDivisor X) (Q : MMP.Mori.PrimeDivisor W)
    (hη : g Q.genericPoint = P.genericPoint) (hU : P.genericPoint ∈ U)
    (w : W) (hw : g w ∈ U) : Q.multiplicityAt w = P.multiplicityAt (g w) := by
  let j := (g ⁻¹ᵁ U).ι
  let t := j ≫ g
  letI : IsIso (g ∣_ U) := hi
  letI : IsOpenImmersion t := by
    dsimp only [t, j]
    rw [← morphismRestrict_ι g U]
    infer_instance
  have hQ : g Q.genericPoint ∈ U := hη ▸ hU
  have mem : Q.genericPoint ∈ Q.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨R, hR⟩ := MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support
    j Q ⟨Q.genericPoint, hQ⟩ mem
  have hgen : j R.genericPoint = Q.genericPoint :=
    (OpenWeilRestriction.genericPoint_primeDivisorMap j R).symm.trans
      (congrArg AlgebraicGeometry.PrimeDivisor.genericPoint hR)
  have hP : OpenWeilRestriction.primeDivisorMap t R = P := by
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    exact (OpenWeilRestriction.genericPoint_primeDivisorMap t R).trans ((congrArg g hgen).trans hη)
  let v : (g ⁻¹ᵁ U).toScheme := ⟨w, hw⟩
  rw [← hR, ← hP]
  exact (multiplicityAt_openPrime j R v).symm.trans (multiplicityAt_openPrime t R v)

/-- The generic point of a surface prime lies outside any finite set of closed points. -/
theorem primeGenericPoint_notMem {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (h : IsSmoothProjectiveIntegralSurface s) (S : Finset X)
    (hp : ∀ p ∈ S, IsClosed ({p} : Set X)) (P : MMP.Mori.PrimeDivisor X) :
    P.genericPoint ∉ S := by
  intro hm
  have hdim := P.coheight_genericPoint
  rw [coheight_eq_two_of_isClosed h.1.toIsVariety h.2.2 (hp _ hm)] at hdim
  exact absurd hdim (by decide)

/-- Every prime other than the specified exceptional prime is the actual strict
transform of a prime downstairs. Its generic point lies in the isomorphism locus. -/
theorem exists_prime_of_ne_exceptional {X : Scheme.{u}} {p : X}
    (hp : IsClosed ({p} : Set X)) (E Q : MMP.Mori.PrimeDivisor (pointBlowUp hp))
    (hE : E.idealSheaf = exceptionalIdeal (quadricPointIdeal p hp)) (hne : Q ≠ E) :
    ∃ P : MMP.Mori.PrimeDivisor X,
      inverseTransformPrimeDivisor (pointBlowUpToBase hp) P = some Q ∧
      pointBlowUpToBase hp Q.genericPoint = P.genericPoint := by
  let b := pointBlowUpToBase hp
  have hη : b Q.genericPoint ≠ p := fun eq => hne
    (eq_of_genericPoint_mem_support
      ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hE Q.genericPoint).2 eq)).symm
  have hV : b Q.genericPoint ∈ biregularLocus b := mem_biregularLocus_blowUpToBase_singleton hp hη
  have ht : Order.coheight (b Q.genericPoint) = 1 :=
    (MMP.Positivity.coheight_map_of_mem_biregularLocus b hV).trans Q.coheight_genericPoint
  let P := AlgebraicGeometry.PrimeDivisor.ofCoheightOne (b Q.genericPoint) ht
  have hm : b Q.genericPoint = P.genericPoint :=
    (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ ht).symm
  exact ⟨P, inverseTransformPrimeDivisor_eq_some_of_map_genericPoint hm hV, hm⟩

end DelPezzo.BlowupCriterion
