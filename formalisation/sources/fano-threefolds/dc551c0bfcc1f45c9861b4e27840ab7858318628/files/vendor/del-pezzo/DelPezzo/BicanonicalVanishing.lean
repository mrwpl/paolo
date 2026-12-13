import DelPezzo.BicanonicalIntersection
import DelPezzo.VanishingProposal

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- An actual sheaf isomorphism preserves vanishing of its global sections. -/
theorem sections_subsingleton_iff_of_iso {X : Scheme.{u}} {L M : X.Modules}
    (e : L ≅ M) :
    Subsingleton (L.val.obj (Opposite.op (⊤ : X.Opens))) ↔
      Subsingleton (M.val.obj (Opposite.op (⊤ : X.Opens))) :=
  ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).mapIso
    e).toLinearEquiv.toEquiv.subsingleton_congr

section Surface

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [IsProper sX]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- The approved actual canonical tensor square is the sheaf of twice any
canonical Cartier representative. -/
theorem bicanonicalBundle_iso_divisorialSheaf (hsm : IsSmoothScheme sX)
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX 2) (hc : K.IsCartier) :
    Nonempty (bicanonicalBundle sX ≅ (K + K).divisorialSheaf) := by
  obtain ⟨e⟩ := canonicalDivisor_global_iso sX hsm hK
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf
  exact ⟨(T.obj (canonicalBundle sX)).mapIso e.symm ≪≫
    (T.mapIso e.symm).app K.divisorialSheaf ≪≫ hc.divisorialSheafTensorIso hc⟩

/-- Negative pairing against an ample divisor excludes every nonzero
divisorial section. The effective zero divisor is allowed to be zero. -/
theorem divisorialSections_subsingleton_of_negative_pair
    (hsm : IsSmoothScheme sX) (hd : topologicalKrullDim X = 2)
    (D A : Divisor X) (hD : D.IsCartier) (hA : A.IsCartier) (ha : A.IsAmple hA) :
    letI := hD.isInvertibleModule_divisorialSheaf
    letI := hA.isInvertibleModule_divisorialSheaf
    surfacePair sX hd.le D.divisorialSheaf A.divisorialSheaf < 0 →
      Subsingleton (D.divisorialSubmodule ⊤) := by
  letI := hD.isInvertibleModule_divisorialSheaf
  letI := hA.isInvertibleModule_divisorialSheaf
  letI : IsIntegral X := (inferInstance : MMP.Mori.IsVariety k sX).toIsIntegral
  intro hneg
  have hzero : ∀ σ : D.divisorialSubmodule ⊤, σ = 0 := by
    intro σ
    by_contra hσ
    let Z := D.zeroDivisor σ hσ
    let hZ := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm Z
    letI := hZ.isInvertibleModule_divisorialSheaf
    have hlin : Z.LinearlyEquivalent D := by
      have h := (Divisor.linearlyEquivalent_principalDivisor_zero
        (Divisor.isUnit_sectionToRationalFunctions hσ).unit).add
        (Divisor.LinearlyEquivalent.refl D)
      simpa only [Z, Divisor.zeroDivisor, zero_add] using h
    have hnonneg := surfacePair_effective_nonneg_of_isAmple sX hsm hd Z
      (D.zeroDivisor_nonneg σ hσ) A hA ha
    have heq := surfacePair_congr_left sX hd.le A.divisorialSheaf hlin.divisorialSheafIso
    omega
  exact ⟨fun σ τ => (hzero σ).trans (hzero τ).symm⟩

end Surface

/-- Every actual global bicanonical section of the approved del Pezzo surface
is zero, at the exact arbitrary-universe proposition approved at 0657914. -/
theorem bicanonicalVanishingStatement_proved : BicanonicalVanishingStatement := by
  intro k _ _ _ X sX hX
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  change HasAmpleAnticanonicalDivisor sX →
    Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens)))
  intro hamp
  obtain ⟨K, hK, hnegK, ha⟩ := hamp
  have hsm := (MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K
  letI := hc.isInvertibleModule_divisorialSheaf
  letI := hnegK.isInvertibleModule_divisorialSheaf
  letI := (hc.add hc).isInvertibleModule_divisorialSheaf
  obtain ⟨m, hm⟩ := canonicalSquareIs_exists sX hsm hX.2.2
  have hmpos := canonicalSquareIs_pos_of_anticanonical sX hsm hX.2.2
    ⟨K, hK, hnegK, ha⟩ hm
  have hsq := (canonicalSquareIs_iff_divisor sX hsm hX.2.2 hK hc m).1 hm
  have hcross : surfacePair sX hX.2.2.le K.divisorialSheaf (-K).divisorialSheaf = -m := by
    rw [surfacePair_comm sX hX.2.2.le K.divisorialSheaf (-K).divisorialSheaf,
      surfacePair_divisor_neg_left sX hX.2.2.le hc, hsq]
  have hneg : surfacePair sX hX.2.2.le (K + K).divisorialSheaf (-K).divisorialSheaf < 0 := by
    rw [surfacePair_divisor_add sX hX.2.2.le hc hc, hcross]
    omega
  have hs := divisorialSections_subsingleton_of_negative_pair sX hsm hX.2.2
    (K + K) (-K) (hc.add hc) hnegK ha hneg
  obtain ⟨e⟩ := bicanonicalBundle_iso_divisorialSheaf sX hsm hK hc
  exact (sections_subsingleton_iff_of_iso e).2 hs

end DelPezzo
