import DelPezzo.CanonicalNegativeProposal
import DelPezzo.BicanonicalVanishing
import MMP.AlgebraicGeometry.MMP.Threefold.Basic
import MMP.AlgebraicGeometry.Positivity.NakaiMoishezonKleiman

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [hX : AlgebraicGeometry.IsProjectiveVariety k sX]

/-- A nef sheaf pairs nonnegatively with any ample sheaf on the surface. -/
theorem surfacePair_nonneg_of_nef_of_ample_sheaf
    (hd : topologicalKrullDim X = 2) (L H : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    (hL : IsNef k sX L) (hH : Stacks.Ample.IsAmple X H) :
    0 ≤ surfacePair sX hd.le L H := by
  letI := invertible_pair L H
  refine MMP.Threefold.Mori.intersectionNumber_nonneg_of_isAmple_of_forall_eq_or_eq
    k sX L H hH ?_ (𝟙 X) 2 hd.le ![L, H] ?_
  · intro j W i _ _ hW
    have h := sheafSelfIntersectionNumber_nonneg_of_isNef k sX hX L hL W i hW
    rwa [sheafSelfIntersectionNumber, Snapper.sheafIntersectionNumber_eq_intersectionNumber] at h
  · intro q
    fin_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl

variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- Kleiman nonnegativity at the identity immersion, in the project's integer pairing. -/
theorem surfacePair_self_nonneg_of_isNef (hd : topologicalKrullDim X = 2)
    (K : Divisor X) (hK : K.IsCartier) (hNef : K.IsNef k sX) :
    letI := hK.isInvertibleModule_divisorialSheaf
    0 ≤ surfacePair sX hd.le K.divisorialSheaf K.divisorialSheaf := by
  letI := hK.isInvertibleModule_divisorialSheaf
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  rw [← mori_selfIntersection_eq_surfacePair]
  exact sheafSelfIntersectionNumber_nonneg_of_isNef k sX hX K.divisorialSheaf
    ((Divisor.isNef_iff k sX K hK).mp hNef) X (𝟙 X) (d := 2) (by rw [hd]; rfl)

/-- In the prime expansion of a nonzero effective divisor, every nonzero term
pairs positively with an ample sheaf, including terms from singular curves. -/
theorem surfacePair_pos_of_effective_ne_zero_of_ample_sheaf
    (hsm : IsSmoothScheme sX) (hd : topologicalKrullDim X = 2)
    (D : Divisor X) (hD : 0 ≤ D) (hne : D ≠ 0) (H : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    (hH : Stacks.Ample.IsAmple X H) :
    let hDc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D
    letI := hDc.isInvertibleModule_divisorialSheaf
    0 < surfacePair sX hd.le D.divisorialSheaf H := by
  classical
  let hDc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D
  letI := hDc.isInvertibleModule_divisorialSheaf
  change 0 < surfacePair sX hd.le D.divisorialSheaf H
  rw [surfacePair_divisor_eq_sum sX hsm hd D H]
  unfold Finsupp.sum
  refine Finset.sum_pos (fun P hP => ?_) (Finsupp.support_nonempty_iff.mpr hne)
  refine mul_pos (lt_of_le_of_ne (hD P) (Finsupp.mem_support_iff.mp hP).symm) ?_
  let C := properCurveOfPrime sX hd P
  let hPc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
    (Finsupp.single P 1 : Divisor X)
  letI := hPc.isInvertibleModule_divisorialSheaf
  change 0 < surfacePair sX hd.le (Divisor.divisorialSheaf (Finsupp.single P 1 : Divisor X)) H
  rw [surfacePair_prime_eq_degree sX hd.le hsm P C rfl hPc, ProperCurve.degree,
    degreeOn_eq_invertibleCurveDegree,
    ← AlgebraicGeometry.intersectionNumber_one_eq_invertibleCurveDegree k sX C.ι C.dim_le H]
  exact AlgebraicGeometry.intersectionNumber_pos k sX C.ι 1 (by rw [C.dim_eq]; rfl)
    (fun _ => H) (fun _ => Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X H hH)

/-- If the bicanonical sections vanish and K is nef, every actual section of
O(-K) is zero. A section without a zero divisor would trivialize O(2K).
Any nonzero effective zero divisor has positive degree against an ample sheaf. -/
theorem anticanonical_sections_subsingleton_of_isNef
    (hsm : IsSmoothScheme sX) (hd : topologicalKrullDim X = 2)
    (K : Divisor X) (hK : K.IsCanonicalDivisor sX 2) (hNef : K.IsNef k sX)
    (hP2 : Subsingleton ((bicanonicalBundle sX).val.obj (Opposite.op (⊤ : X.Opens)))) :
    Subsingleton ((-K).divisorialSubmodule ⊤) := by
  classical
  letI : IsIntegral X := hX.toIsVariety.toIsIntegral
  let hKc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K
  letI := hKc.isInvertibleModule_divisorialSheaf
  letI := hKc.neg.isInvertibleModule_divisorialSheaf
  have hzero : ∀ σ : (-K).divisorialSubmodule ⊤, σ = 0 := by
    intro σ
    by_contra hσ
    let Z := (-K).zeroDivisor σ hσ
    have hlin : Z.LinearlyEquivalent (-K) := by
      have h := (Divisor.linearlyEquivalent_principalDivisor_zero
        (Divisor.isUnit_sectionToRationalFunctions hσ).unit).add
        (Divisor.LinearlyEquivalent.refl (-K))
      simpa only [Z, Divisor.zeroDivisor, zero_add] using h
    by_cases hZ : Z = 0
    · have hK0 : K.LinearlyEquivalent (0 : Divisor X) := by
        simpa only [hZ, neg_zero, neg_neg] using hlin.neg.symm
      have hKK : (K + K).LinearlyEquivalent 0 := by simpa only [add_zero] using hK0.add hK0
      obtain ⟨e⟩ := bicanonicalBundle_iso_divisorialSheaf sX hsm hK hKc
      have hunit := (sections_subsingleton_iff_of_iso
        (e ≪≫ hKK.divisorialSheafIso ≪≫ Divisor.divisorialSheafZeroIso)).mp hP2
      exact not_subsingleton Γ(X, ⊤) hunit
    · obtain ⟨_, H, hHinv, hrel⟩ := Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective
        sX hX.isProjective.isHQuasiProjective
      letI : Stacks.Ample.IsInvertibleModule X H := hHinv
      have hH := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine sX H hrel
      let hZc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm Z
      letI := hZc.isInvertibleModule_divisorialSheaf
      have hpos := surfacePair_pos_of_effective_ne_zero_of_ample_sheaf sX hsm hd Z
        ((-K).zeroDivisor_nonneg σ hσ) hZ H hH
      have heq := surfacePair_congr_left sX hd.le H hlin.divisorialSheafIso
      have hneg := surfacePair_divisor_neg_left sX hd.le hKc H
      have hmix := surfacePair_nonneg_of_nef_of_ample_sheaf sX hd K.divisorialSheaf H
        ((Divisor.isNef_iff k sX K hKc).mp hNef) hH
      omega
  exact ⟨fun σ τ => (hzero σ).trans (hzero τ).symm⟩

end DelPezzo
