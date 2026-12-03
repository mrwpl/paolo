import DelPezzo.MinimalDelPezzoMembers
import DelPezzo.MinimalDelPezzoDoublePoint

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open MMP.Threefold.Resolution

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)

/-- A smooth rational prime whose class has only reduced irreducible members
has self-intersection at most one. The auxiliary blowup is taken at one
closed point; the prime and its linear system live on the original surface. -/
theorem self_le_one_of_only_prime_members [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]
    (K : Divisor A.X) (hK : A.IsCanonical K)
    (C : MMP.Mori.PrimeDivisor A.X) (hr : MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf)
    (prime : ∀ Z : Divisor A.X, 0 ≤ Z → Z.LinearlyEquivalent (Finsupp.single C 1) →
      ∃ P : MMP.Mori.PrimeDivisor A.X, Z = Finsupp.single P 1) :
    A.primeDegree (Finsupp.single C 1) C ≤ 1 := by
  classical
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let L : Divisor A.X := Finsupp.single C 1
  let n := A.primeDegree L C
  change n ≤ 1
  by_contra! hlt
  have hn : 2 ≤ n := by omega
  obtain ⟨p, _, hp⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty : (Set.univ : Set A.X).Nonempty)
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p}, hp⟩ : Closeds A.X)
  let f := blowUpToBase I
  let B := A.pointBlowup p hp
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  letI : MMP.Mori.IsVariety k B.s := B.surface.1.toIsVariety
  letI : Smooth B.s := B.surface.2.1
  letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
  letI : IsNormal B.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field B.s)
  letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
  letI : IsLocallyNoetherian (blowUp I) := ‹IsLocallyNoetherian B.X›
  letI : IsNormal (blowUp I) := ‹IsNormal B.X›
  letI : CompactSpace (blowUp I) := ‹CompactSpace B.X›
  obtain ⟨_, _, _, pr, bir, _, F, hF, _, minus⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve
      A.s A.surface.1.toIsVariety A.surface.2.2 hp
  letI : IsProjective f := pr
  letI : IsProper f := pr.isProper
  letI : IsProper (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{p}, hp⟩)) := pr.isProper
  letI : IsDominant f := bir.isDominant
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : IsIntegral B.X := B.surface.1.toIsVariety.toIsIntegral
  letI : Finite (irreducibleComponents A.X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  letI : Finite (irreducibleComponents B.X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  let varA : MMP.Mori.IsNormalVariety k A.s := ⟨A.surface.1.toIsVariety, inferInstance⟩
  let varB : MMP.Mori.IsNormalVariety k B.s := ⟨B.surface.1.toIsVariety, inferInstance⟩
  let smA := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let smB := (MMP.Mori.isSmoothScheme_iff B.s).2 B.surface.2.1
  let cA := isCartier_of_isSmoothScheme smA
  let cB := isCartier_of_isSmoothScheme smB
  let avoid (D : Divisor A.X) :=
    blowUpToBase_componentGenericPoint_notMem_supp A.surface.1.toIsVariety A.surface.2.2 hp D
  let pb (D : Divisor A.X) : Divisor B.X := Divisor.pullback (f := f) D (cA D) (avoid D)
  let E : Divisor B.X := Finsupp.single F 1
  have sheaf (D : Divisor A.X) :
      (pb D).divisorialSheaf ≅ (Scheme.Modules.pullback f).obj D.divisorialSheaf :=
    (Divisor.isPullback_pullback (f := f) (cA D) (avoid D)).divisorialSheafIso (hBc := cA D)
  have pair (D H : Divisor A.X) : B.divisorPair (pb D) (pb H) = A.divisorPair D H := by
    letI := (cA D).isInvertibleModule_divisorialSheaf
    letI := (cA H).isInvertibleModule_divisorialSheaf
    letI := (cB (pb D)).isInvertibleModule_divisorialSheaf
    letI := (cB (pb H)).isInvertibleModule_divisorialSheaf
    letI : SheafOfModules.IsInvertible B.X.presheaf B.X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj D.divisorialSheaf) :=
      AlgebraicGeometry.isInvertible_pullbackObj f D.divisorialSheaf
    letI : SheafOfModules.IsInvertible B.X.presheaf B.X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj H.divisorialSheaf) :=
      AlgebraicGeometry.isInvertible_pullbackObj f H.divisorialSheaf
    exact (surfacePair_congr_left B.s B.surface.2.2.le (pb H).divisorialSheaf (sheaf D)).trans
      ((surfacePair_congr_right B.s B.surface.2.2.le _ (sheaf H)).trans
        (@surfacePair_pullback_degree_one k _ B.X A.X B.s A.s _ _ _ _ f pr.isProper bir.isDominant
          rfl B.surface.2.2 A.surface.2.2
          (@degreeOver_eq_one_of_birational B.X A.X _ _ f bir bir.isDominant
            pr.isProper.toLocallyOfFiniteType) D.divisorialSheaf H.divisorialSheaf _ _))
  have contracted : (properCurveOfPrime B.s B.surface.2.2 F).IsContractedBy f := by
    intro x hx
    change x ∈ closure ({F.genericPoint} : Set (blowUp I)) at hx
    have hxF : x ∈ F.support := by rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    have hη : F.genericPoint ∈ F.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hF x).mp hxF).trans
      ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hF F.genericPoint).mp hη).symm
  have orth (D : Divisor A.X) : B.divisorPair E (pb D) = 0 := by
    letI := (cA D).isInvertibleModule_divisorialSheaf
    letI := (cB (pb D)).isInvertibleModule_divisorialSheaf
    letI := (cB E).isInvertibleModule_divisorialSheaf
    letI : SheafOfModules.IsInvertible B.X.presheaf B.X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj D.divisorialSheaf) :=
      AlgebraicGeometry.isInvertible_pullbackObj f D.divisorialSheaf
    change surfacePair B.s B.surface.2.2.le E.divisorialSheaf (pb D).divisorialSheaf = 0
    rw [surfacePair_prime_eq_degree B.s B.surface.2.2.le smB F (properCurveOfPrime B.s B.surface.2.2 F)
      rfl (cB E), properCurve_degree_iso B.s _ (sheaf D)]
    exact MMP.Mori.ProperCurve.degree_pullback_eq_zero_of_isContractedBy f rfl _ contracted _
  have exc : B.divisorPair E E = -1 :=
    surfacePair_prime_self_eq_neg_one B.s smB B.surface.2.2 F minus (cB E)
  have kb : B.IsCanonical (pb K + E) := isCanonicalDivisor_pullback_add_single_blowUp_singleton
    A.surface.1.toIsVariety smA A.surface.2.2 hp hF hK
  let push : Divisor B.X →+ Divisor A.X := MMP.Mori.RationalMap.transformDivisor (R := ℤ) f.toRationalMap
  have pp (D : Divisor A.X) : push (pb D) = D :=
    MMP.Positivity.transformDivisor_of_isPullback_divisor (f := f) varA varB bir (cA D)
      (Divisor.isPullback_pullback (f := f) (cA D) (avoid D))
  have pe : push E = 0 :=
    transformDivisor_exceptional_pointBlowup A.s A.surface.1.toIsVariety A.surface.2.2 hp F hF
  let W := pb L - (2 : ℤ) • E
  have pw : push W = L := by
    change push (pb L - (2 : ℤ) • E) = L
    rw [map_sub, map_zsmul, pp, pe, smul_zero, sub_zero]
  have ak := (A.prime_adjunction_projectiveLine_iff K hK C).2.mpr hr
  change A.primeDegree K C + n = -2 at ak
  have lc : A.divisorPair L K = -2 - n := by
    rw [A.divisorPair_single_eq_primeDegree C K]
    omega
  have ll : A.divisorPair L L = n := A.divisorPair_single_eq_primeDegree C L
  have empty : Subsingleton (B.divisorSections (pb K + E - W)) := by
    apply divisorialSections_subsingleton_of_birational_pushforward A.s f varA varB bir (pb K + E - W)
    change Subsingleton (Divisor.divisorialSubmodule (push (pb K + E - W)) ⊤)
    rw [map_sub, map_add, pp, pe, pw, add_zero]
    apply A.divisorSections_subsingleton_of_negative_prime_pair (K - L) C (by change 0 ≤ n; omega)
    change A.divisorPair (K - L) L < 0
    rw [A.divisorPair_sub_left, A.divisorPair_comm K L, lc, ll]
    omega
  obtain ⟨Z, hZ, lin, noPrime⟩ := B.double_point_member_of_rational_system (pb K) (pb L) E n hn kb
    ((pair L L).trans ll) ((pair L K).trans lc) (orth L) (orth K) exc empty
  have pushlin : (push Z).LinearlyEquivalent (push W) := transformDivisor_linearlyEquivalent A.s f varA varB bir lin
  rw [pw] at pushlin
  obtain ⟨P, hP⟩ := prime (push Z) (MMP.Mori.RationalMap.transformDivisor_nonneg f.toRationalMap hZ)
    pushlin
  obtain ⟨Q, _, hQ⟩ := eq_single_add_exceptional_of_prime_pushforward A.s A.surface.1.toIsVariety
    A.surface.2.2 hp F hF Z P hP
  exact noPrime Q (Z F) (hZ F) hQ

/-- On the original minimal del Pezzo, a smooth rational prime of least
anticanonical degree has square zero or one. -/
theorem exists_square_zero_or_one_rational_prime (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (hneg : ∀ P, A.primeDegree K P < 0)
    (hex : A.HasCanonicalNegativeSmoothRationalPrime K) :
    ∃ C : MMP.Mori.PrimeDivisor A.X, MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf ∧
      (A.primeDegree (Finsupp.single C 1) C = 0 ∨ A.primeDegree (Finsupp.single C 1) C = 1) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  obtain ⟨C, hr, least⟩ := A.exists_least_anticanonical_degree_rational_prime K hneg hex
  have hs := A.primeDegree_self_nonneg_of_isMinimal hm K C hK (hneg C)
  have upper := A.self_le_one_of_only_prime_members K hK C hr
    (A.effective_member_eq_prime_of_least_degree K hK hneg C hr hs least)
  exact ⟨C, hr, by omega⟩

end DelPezzo.CastelnuovoSurface
