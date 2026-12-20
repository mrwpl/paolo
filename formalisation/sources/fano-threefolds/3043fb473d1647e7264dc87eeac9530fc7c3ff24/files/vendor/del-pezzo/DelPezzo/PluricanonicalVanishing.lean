import DelPezzo.PluricanonicalProposal
import DelPezzo.BicanonicalVanishing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

section Surface

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [IsProper sX]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- Integer scalar compatibility of the existing additive divisor pairing. -/
theorem surfacePair_divisor_zsmul (hsm : IsSmoothScheme sX)
    (hd : topologicalKrullDim X ≤ 2) (D : Divisor X) (m : ℤ) (N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] :
    letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
    letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
      (m • D : Divisor X)).isInvertibleModule_divisorialSheaf
    surfacePair sX hd (m • D : Divisor X).divisorialSheaf N =
      m * surfacePair sX hd D.divisorialSheaf N := by
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
  let φ : Divisor X →+ ℤ := AddMonoidHom.mk'
    (fun E => by
      letI := (hc E).isInvertibleModule_divisorialSheaf
      exact surfacePair sX hd E.divisorialSheaf N)
    (fun E F => by
      exact surfacePair_divisor_add sX hd (hc E) (hc F) N)
  change φ (m • D) = m * φ D
  rw [map_zsmul, smul_eq_mul]

/-- Full pluricanonical vanishing for every canonical representative and
every positive integer. The conclusion is the actual global section carrier. -/
theorem pluricanonical_sections_subsingleton
    (hsm : IsSmoothScheme sX) (hd : topologicalKrullDim X = 2)
    (hamp : HasAmpleAnticanonicalDivisor sX)
    (K : Divisor X) (hK : K.IsCanonicalDivisor sX 2) (m : ℤ) (hm : 0 < m) :
    Subsingleton (((m • K : Divisor X).divisorialSheaf).val.obj
      (Opposite.op (⊤ : X.Opens))) := by
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K
  letI := hc.isInvertibleModule_divisorialSheaf
  letI := hc.neg.isInvertibleModule_divisorialSheaf
  letI := (hc.zsmul m).isInvertibleModule_divisorialSheaf
  obtain ⟨K₀, hK₀, hneg₀, ha₀⟩ := hamp
  have ha : (-K).IsAmple hc.neg :=
    (canonical_representative_ample_iff sX hsm hK₀ hK hneg₀ hc.neg).1 ha₀
  obtain ⟨d, hdK⟩ := canonicalSquareIs_exists sX hsm hd
  have hdpos := canonicalSquareIs_pos_of_anticanonical sX hsm hd
    ⟨K₀, hK₀, hneg₀, ha₀⟩ hdK
  have hsq := (canonicalSquareIs_iff_divisor sX hsm hd hK hc d).1 hdK
  have hformula : surfacePair sX hd.le (m • K : Divisor X).divisorialSheaf
      (-K).divisorialSheaf = -(m * d) := by
    rw [surfacePair_divisor_zsmul sX hsm hd.le K m (-K).divisorialSheaf,
      surfacePair_comm sX hd.le K.divisorialSheaf (-K).divisorialSheaf,
      surfacePair_divisor_neg_left sX hd.le hc K.divisorialSheaf, hsq, mul_neg]
  have hnegative : surfacePair sX hd.le (m • K : Divisor X).divisorialSheaf
      (-K).divisorialSheaf < 0 := by
    rw [hformula]
    exact neg_lt_zero.mpr (mul_pos hm hdpos)
  exact divisorialSections_subsingleton_of_negative_pair sX hsm hd
    (m • K) (-K) (hc.zsmul m) hc.neg ha hnegative

end Surface

/-- Book Lemma 2.5 (`dp:pluricanonical-vanishing`) at the recorded exact
arbitrary-universe statement, for every integer m>0 and every canonical K. -/
theorem pluricanonicalVanishingStatement_proved : PluricanonicalVanishingStatement := by
  intro k _ _ _ X sX hX
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  change HasAmpleAnticanonicalDivisor sX →
    ∀ (K : MMP.Mori.Divisor X), K.IsCanonicalDivisor sX 2 →
      ∀ (m : ℤ), 0 < m →
        Subsingleton (((m • K : Divisor X).divisorialSheaf).val.obj
          (Opposite.op (⊤ : X.Opens)))
  intro hamp K hK m hm
  exact pluricanonical_sections_subsingleton sX
    ((MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1) hX.2.2 hamp K hK m hm

end DelPezzo
