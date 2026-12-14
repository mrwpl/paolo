import FanoThreefolds.PanelBDegreeFiveEmbedding
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity

/-! The complete linear system of a primitive index-two polarization of cube at least three. -/
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace FanoThreefolds.PanelB

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible
attribute [local instance] FanoThreefolds.PanelB.recognitionFixedMonoidal

/-- A positive additive degree forbids a generator from being the sum of two
effective positive multiples. The degree of the generator is arbitrary. -/
private theorem primitive_no_positive_split {P : Type*} [AddCommGroup P]
    (h : P) (gen : Function.Bijective (zmultiplesHom P h)) (v : P →+ ℤ) {a b : P}
    (total : a + b = h) (ha : 0 < v a) (hb : 0 < v b) : False := by
  obtain ⟨i, hi⟩ := gen.2 a
  obtain ⟨j, hj⟩ := gen.2 b
  change i • h = a at hi
  change j • h = b at hj
  have pos : 0 < v h := by rw [← total, map_add]; omega
  have mult (t : ℤ) : v (t • h) = t * v h := by rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  have pi : 0 < i := pos_of_mul_pos_left (by rw [← mult, hi]; exact ha) pos.le
  have pj : 0 < j := pos_of_mul_pos_left (by rw [← mult, hj]; exact hb) pos.le
  have sum : i + j = (1 : ℤ) := gen.1 (by
    change (i + j) • h = (1 : ℤ) • h
    rw [add_zsmul, hi, hj, total, one_zsmul])
  omega

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H invH)))

include hd ample sq gen in
private theorem primitive_fixedPart_eq_top (B : X.IdealSheafData) [effB : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (M : X.Modules) [invM : Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H) (f : M ⟶ H)
    (onto : Function.Surjective (f.app ⊤)) : B = ⊤ := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s M
  letI := recognitionSectionsFinite s M
  let f₀ : globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k s H :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).map f)).hom
  have rankH := indexTwoSectionCount s hd H ample sq
  have pos := selfIntersectionNumber_pos k s (𝟙 X) 3 hd H ample
  have rankM : 2 ≤ Module.finrank k (globalSectionsOverField k s M) := by
    have le := LinearMap.finrank_le_finrank_of_surjective (f := f₀) onto
    omega
  letI : Nontrivial (globalSectionsOverField k s M) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : globalSectionsOverField k s M)
  let A := zeroScheme X M (a : Γ(M, ⊤))
  let t := Stacks.SheafOfModules.sectionsOfTop M (a : Γ(M, ⊤))
  have value : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  have regular := isRegularSection_of_eval_top_ne_zero M t (value.trans_ne ha)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor A := by
    have eff := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M t).2 regular
    rwa [value] at eff
  let line : M ≅ Stacks.Divisors.divisorSheaf A := invertibleSheafIsoZeroSchemeOfIsRegularSection M t regular ≪≫
    eqToIso (congrArg (fun z : Γ(M, ⊤) => Stacks.Divisors.divisorSheaf (zeroScheme X M z)) value)
  let h := X.picardClass H invH
  let m := X.picardClass M invM
  let b := Stacks.Divisors.picardClass B
  let p := picardIntersection k s (𝟙 X) 3 hd.le
  let φ : X.picardGroup →+ ℤ := (p.toLinearMap (fun _ => h) 0).toAddMonoidHom
  have eval (v : X.picardGroup) : φ v = p ![v,h,h] := by
    change p (Function.update (fun _ => h) 0 v) = _
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have split : b + m = h := by
    rw [add_comm]
    exact (Stacks.SheafOfModules.picardClass_schemeTensor X M (Stacks.Divisors.divisorSheaf B) invM _).symm.trans
      ((X.picardClass_eq_iff _ _ _ _).2 ⟨e⟩)
  have classA : Stacks.Divisors.picardClass A = m := (X.picardClass_eq_iff _ _ _ _).2 ⟨line.symm⟩
  have pm : 0 < φ m := by
    rw [eval, ← classA]
    exact fixedDivisor_ampleSquare_positive s hd H ample A (fixedRestrictedZero_nonempty_of_rank s M rankM a ha)
  by_contra nonempty
  have supp : (B.support : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hb =>
    nonempty ((Scheme.IdealSheafData.support_eq_bot_iff B).mp (SetLike.coe_injective hb))
  have pb : 0 < φ b := (eval b).symm ▸ fixedDivisor_ampleSquare_positive s hd H ample B supp
  exact primitive_no_positive_split h gen φ split pb pm

include hd ample sq gen in
/-- Some global polarization section restricts nontrivially to each integral surface. -/
theorem primitivePolarization_noFixedDivisor (P : X.IdealSheafData) (prime : IsIntegral P.subscheme)
    (dim : topologicalKrullDim P.subscheme = 2) :
    ∃ t : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H t ≠ 0 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : IsIntegral P.subscheme := prime
  have rank := indexTwoSectionCount s hd H ample sq
  have pos := selfIntersectionNumber_pos k s (𝟙 X) 3 hd H ample
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (w : Γ(H, ⊤))
  obtain ⟨B,eff,M,inv,e,bij,product,moves⟩ := exists_fixedResidualSystem (isRegular_of_smooth_over_field s) H t
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne hw)
  letI := eff
  letI := inv
  let f := fixedResidualMultiply M B ≫ e.hom
  have free := fixedResidual_detects_surfaces s hd M moves
  have empty := primitive_fixedPart_eq_top s hd H ample sq gen B M e f bij.2
  obtain ⟨a, ha⟩ := free P prime dim
  have avoids := fixedPrime_nonvanishing P M a ha
  let y := P.subschemeι (genericPoint P.subscheme)
  have na : a ≠ 0 := by
    intro eq
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff, eq, map_zero] at avoids
    exact avoids (Submodule.zero_mem _)
  refine ⟨f.app ⊤ a, fixedRestriction_ne_zero_of_generic P H _ ?_⟩
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H _ y).2
  change y ∉ (zeroScheme X H (f.app ⊤ a)).support
  rw [product a na, empty, Scheme.IdealSheafData.top_mul]
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M a y).1 avoids

include ample sq gen in
/-- Over the original field the complete polarization of a primitive index-two
threefold of degree d ≥ 3 embeds the source in polynomial projective (d+1)-space. -/
theorem primitive_completeEmbedding_of_three_le
    (large : 3 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H) :
    let n := (selfIntersectionNumber k s (𝟙 X) 3 hd.le H).toNat + 1
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n), IsClosedImmersion j ∧
      j ≫ projToSpecCoeff k n = s ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k n) 1) ≅ H) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k n) 1)) := by
  let n := (selfIntersectionNumber k s (𝟙 X) 3 hd.le H).toNat + 1
  have rank := indexTwoSectionCount s hd H ample sq
  have count : Module.finrank k (globalSectionsOverField k s H) = n + 1 := by dsimp [n]; omega
  have moves := primitivePolarization_noFixedDivisor s hd H ample sq gen
  exact completePolynomialEmbedding_of_degreeTwo s H n count
    (indexTwoPolarization_separates_of_noFixed s hd H ample sq large moves)

end FanoThreefolds.PanelB
