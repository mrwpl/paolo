import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.QuadricsResidualComponents
import FanoThreefolds.QuadricsNumerics

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance solidGenerationFixedMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2)

include hd ample square cube in
/-- The complete polarization system of an index-two threefold of degree two has four sections. -/
theorem doubleSolidSectionCount : Module.finrank k (globalSectionsOverField k s H) = 4 := by
  have h := indexTwoSectionCount s hd H ample square
  rw [cube] at h
  omega

include cube in
private theorem noThreePositiveIntersections (b m : X.picardGroup)
    (split : b + m = X.picardClass H hH) :
    let h := X.picardClass H hH
    let p := picardIntersection k s (𝟙 X) 3 hd.le
    0 < p ![b,h,h] → 0 < p ![b,m,h] → 0 < p ![m,m,h] → False := by
  intro h p posB mixed posM
  have two : p ![h,h,h] = 2 := by
    have e : (![h,h,h] : Fin 3 → X.picardGroup) = fun _ => h := by funext i; fin_cases i <;> rfl
    rw [e]
    exact (picardIntersection_picardClass k s (𝟙 X) 3 hd.le (fun _ => H)).trans cube
  have first (v : X.picardGroup) : Function.update ![b,h,h] 0 v = ![v,h,h] := by
    funext i; fin_cases i <;> simp [Function.update]
  have second (v : X.picardGroup) : Function.update ![m,b,h] 1 v = ![m,v,h] := by
    funext i; fin_cases i <;> simp [Function.update]
  have a := p.map_update_add ![b,h,h] 0 b m
  have c := p.map_update_add ![m,b,h] 1 b m
  simp only [first, show b + m = h from split] at a
  simp only [second, show b + m = h from split] at c
  let q : Fin 3 → X.picardGroup := ![b,m,h]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have perm := intersectionNumber_comp_perm k s (𝟙 X) 3 hd.le (fun j => picardRep (q j)) σ
  change p (fun j => q (σ j)) = p ![b,m,h] at perm
  have swap : (fun j => q (σ j)) = ![m,b,h] := by
    funext j; fin_cases j <;> simp [q, σ, Equiv.swap_apply_def]
  rw [swap] at perm
  omega

include hd ample square cube in
private theorem doubleSolidFixedPart_eq_top (B : X.IdealSheafData)
    [eff : Stacks.Divisors.IsEffectiveCartierDivisor B] (M : X.Modules)
    [hM : Stacks.Ample.IsInvertibleModule X M] (polarization : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H)
    (f : M ⟶ H)
    (bij : Function.Bijective (f.app ⊤))
    (product : ∀ a : Γ(M, ⊤), a ≠ 0 → zeroScheme X H (f.app ⊤ a) = B * zeroScheme X M a)
    (free : ∀ P : X.IdealSheafData, IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
      ∃ a : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M a ≠ 0) : B = ⊤ := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s M
  letI := recognitionSectionsFinite s M
  have nH := doubleSolidSectionCount s hd H ample square cube
  let f₀ : globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k s H :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).map f)).hom
  have nM : 4 ≤ Module.finrank k (globalSectionsOverField k s M) := by
    have le := LinearMap.finrank_le_finrank_of_surjective (f := f₀) bij.2
    omega
  letI : Nontrivial (globalSectionsOverField k s M) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : globalSectionsOverField k s M)
  obtain ⟨a, ha, _, high⟩ := residualSection_highRankComponents s hd H ample 3 (by decide)
    (by omega) (by omega) M f bij.2 ⟨v,hv⟩ free ∅ Set.finite_empty (by simp)
  let A := zeroScheme X M a
  let ta := Stacks.SheafOfModules.sectionsOfTop M a
  have value : ta.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M a
  have regular := isRegularSection_of_eval_top_ne_zero M ta (value.trans_ne ha)
  letI eA : Stacks.Divisors.IsEffectiveCartierDivisor A := by
    have e := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M ta).2 regular
    rwa [value] at e
  let line : M ≅ Stacks.Divisors.divisorSheaf A := invertibleSheafIsoZeroSchemeOfIsRegularSection M ta regular ≪≫
    eqToIso (congrArg (fun x : Γ(M, ⊤) => Stacks.Divisors.divisorSheaf (zeroScheme X M x)) value)
  have hclass : Stacks.Divisors.picardClass A = X.picardClass M hM := (X.picardClass_eq_iff _ _ _ _).2 ⟨line.symm⟩
  obtain ⟨x,hx⟩ := fixedRestrictedZero_nonempty_of_rank s M (by omega) a ha
  obtain ⟨P, prime, dim, _, inc⟩ := exists_member_surface_through s hd A eA x hx
  letI : IsIntegral P.subscheme := prime
  have rank := high P prime dim inc
  by_contra hB
  have ne : (B.support : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
    hB ((Scheme.IdealSheafData.support_eq_bot_iff B).mp (SetLike.coe_injective h))
  have nz (v : Γ(M, ⊤)) (hv : v ≠ 0) : f.app ⊤ v ≠ 0 :=
    fun eq => hv (bij.1 (eq.trans (map_zero (f.app ⊤).hom).symm))
  have split : Stacks.Divisors.picardClass B + X.picardClass M hM = X.picardClass H hH := by
    rw [add_comm]
    exact (Stacks.SheafOfModules.picardClass_schemeTensor X M (Stacks.Divisors.divisorSheaf B) hM _).symm.trans
      ((X.picardClass_eq_iff _ _ _ _).2 ⟨polarization⟩)
  obtain ⟨b, hb, rb⟩ := fixedCartier_regularSection s hd M ⟨a,ha⟩ free B eff
  let t := Stacks.SheafOfModules.sectionsOfTop H (f.app ⊤ b)
  have ht : t.eval (op ⊤) = f.app ⊤ b := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have reg := isRegularSection_of_eval_top_ne_zero H t (ht.trans_ne (nz b hb))
  have meetsB := generationMemberFactorsMeet s hd H ample square t reg B (zeroScheme X M b)
    (by rw [ht]; exact product b hb) ne ((fixedMeeting_of_restrictionRank s P M rank b).mono fun _ hx => hx.2)
  have bm := fixedIntersection_positive_of_regular_restriction s hd H ample B M b rb meetsB
  obtain ⟨c, _, rc⟩ := fixedCartier_regularSection s hd M ⟨a,ha⟩ free A eA
  have meetsA := (fixedMeeting_of_restrictionRank s P M rank c).mono
    (show (P.support : Set X) ∩ (zeroScheme X M c).support ⊆
      (A.support : Set X) ∩ (zeroScheme X M c).support from fun _ hx => ⟨inc hx.1,hx.2⟩)
  have mm := fixedIntersection_positive_of_regular_restriction s hd H ample A M c rc meetsA
  rw [hclass] at mm
  exact noThreePositiveIntersections s hd H cube _ _ split (fixedDivisor_ampleSquare_positive s hd H ample B ne) bm mm

include hd ample square cube in
/-- Every integral prime surface on the supplied threefold sees a nonzero polarization section. -/
theorem doubleSolidNoFixedDivisor (P : X.IdealSheafData) (prime : IsIntegral P.subscheme)
    (dim : topologicalKrullDim P.subscheme = 2) :
    ∃ t : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H t ≠ 0 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : IsIntegral P.subscheme := prime
  have rank := doubleSolidSectionCount s hd H ample square cube
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (w : Γ(H, ⊤))
  obtain ⟨B,eff,M,inv,e,bij,product,moves⟩ := exists_fixedResidualSystem (isRegular_of_smooth_over_field s) H t
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne hw)
  letI := eff
  letI := inv
  let f := fixedResidualMultiply M B ≫ e.hom
  have free := fixedResidual_detects_surfaces s hd M moves
  have empty := doubleSolidFixedPart_eq_top s hd H ample square cube B M e f bij product free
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

end FanoThreefolds
