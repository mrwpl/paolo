import FanoThreefolds.QuadricsResidualComponents
import FanoThreefolds.QuadricsNumerics

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance quadricsResidualIntersectionsMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private abbrev Pic (X : Scheme.{u}) := Stacks.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf

/-- In degree four the positive integral fixed/mixed/moving intersections
have exactly the values 1, 2, 1. The evenness uses the canonical identity. -/
theorem residualIntersection_four {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4)
    (b m : Pic X) (split : b + m = X.picardClass H hH) :
    let h := X.picardClass H hH
    let p := picardIntersection k s (𝟙 X) 3 hd.le
    0 < p ![b,h,h] → 0 < p ![b,m,h] → 0 < p ![m,m,h] →
      p ![b,h,h] = 1 ∧ p ![b,m,h] = 2 ∧ p ![m,m,h] = 1 := by
  classical
  intro h p posB mixed posM
  have four : p ![h,h,h] = 4 := by
    have he : (![h,h,h] : Fin 3 → Pic X) = fun _ => h := by funext j; fin_cases j <;> rfl
    rw [he]
    exact (picardIntersection_picardClass k s (𝟙 X) 3 hd.le (fun _ => H)).trans cube
  have e₀ (x : Pic X) : Function.update ![b,h,h] 0 x = ![x,h,h] := by
    funext j; fin_cases j <;> simp [Function.update]
  have e₁ (x : Pic X) : Function.update ![m,b,h] 1 x = ![m,x,h] := by
    funext j; fin_cases j <;> simp [Function.update]
  have a := p.map_update_add ![b,h,h] 0 b m
  have c := p.map_update_add ![m,b,h] 1 b m
  simp only [e₀, show b + m = h from split] at a
  simp only [e₁, show b + m = h from split] at c
  let q : Fin 3 → Pic X := ![b,m,h]
  let perm : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have swap : (fun j => q (perm j)) = ![m,b,h] := by
    funext j; fin_cases j <;> simp [q,perm,Equiv.swap_apply_def]
  have symm := intersectionNumber_comp_perm k s (𝟙 X) 3 hd.le (fun j => picardRep (q j)) perm
  change p (fun j => q (perm j)) = p ![b,m,h] at symm
  rw [swap] at symm
  obtain ⟨n, hn⟩ := fixedIntersection_even s hd H sq b m split
  change p ![b,m,h] = n + n at hn
  omega

/-- A residual line bundle with at least two independent sections on an
integral surface has positive mixed intersection there with the ample
polarization. This applies to singular integral surfaces. -/
theorem residualSurface_mixed_positive {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} [IsIntegral Y] (s : X ⟶ Spec (.of k)) [IsProper s]
    (i : Y ⟶ X) [IsClosedImmersion i] (dim : topologicalKrullDim Y = 2)
    (M H : X.Modules) [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (rank : 2 ≤ Module.finrank k (globalSectionsOverField k (i ≫ s) ((Scheme.Modules.pullback i).obj M))) :
    let L : Fin 2 → X.Modules := ![M,H]
    letI (j : Fin 2) : Stacks.Ample.IsInvertibleModule X (L j) := by fin_cases j <;> dsimp [L] <;> infer_instance
    0 < intersectionNumber k s i 2 dim.le L := by
  intro L
  letI hL (j : Fin 2) : Stacks.Ample.IsInvertibleModule X (L j) := by
    fin_cases j <;> dsimp [L] <;> infer_instance
  letI : LocallyOfFiniteType i := @instLocallyOfFiniteTypeOfIsClosedImmersion _ _ i inferInstance
  letI : LocallyOfFiniteType (i ≫ s) := locallyOfFiniteType_comp i s
  let G := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule Y G := isInvertible_pullbackObj i M
  have grank : 2 ≤ Module.finrank k (globalSectionsOverField k (i ≫ s) G) := rank
  letI : Nontrivial (globalSectionsOverField k (i ≫ s) G) :=
    Module.nontrivial_of_finrank_pos (R := k) (M := globalSectionsOverField k (i ≫ s) G)
      ((by decide : 0 < 2).trans_le grank)
  obtain ⟨v, hv⟩ := exists_ne (0 : globalSectionsOverField k (i ≫ s) G)
  let t := Stacks.SheafOfModules.sectionsOfTop G (v : Γ(G, ⊤))
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top G _
  let D := zeroScheme Y G (t.eval (op ⊤))
  have reg := isRegularSection_of_eval_top_ne_zero G t (ht.trans_ne hv)
  letI hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y G t).2 reg
  obtain ⟨y, hy⟩ := fixedRestrictedZero_nonempty_of_rank (i ≫ s) G rank (v : Γ(G, ⊤)) hv
  have nonempty : Nonempty (zeroScheme Y G (v : Γ(G, ⊤))).subscheme := ⟨⟨y,hy⟩⟩
  letI : Nonempty D.subscheme := (congrArg (fun x : Γ(G, ⊤) =>
    Nonempty (zeroScheme Y G x).subscheme) ht).mpr nonempty
  have dimD := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k (i ≫ s) D hD (d := 1) dim
  rw [intersectionNumber_eq_of_isEffectiveCartierDivisor k s i 1 dim.le L D dimD.le
    (invertibleSheafIsoZeroSchemeOfIsRegularSection G t reg)]
  apply intersectionNumber_pos k s (D.subschemeι ≫ i) 1 dimD
  intro j; fin_cases j; exact ample

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible
set_option maxHeartbeats 700000

/-- On an integral Cohen--Macaulay surface of mixed degree one, an invertible
sheaf whose sections have nonzero image in the ambient polarization has at
most three sections. The degree-one curve is chosen through a point where
this image is nonvanishing, so the degree comparison survives restriction. -/
theorem residualSurface_sections_le_three {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} [IsIntegral Y] (s : X ⟶ Spec (.of k)) [IsProper s]
    (i : Y ⟶ X) [IsClosedImmersion i] (dim : topologicalKrullDim Y = 2)
    (cm : IsCohenMacaulay Y) (M H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (g : (Scheme.Modules.pullback i).obj M ⟶ (Scheme.Modules.pullback i).obj H)
    (w : Γ((Scheme.Modules.pullback i).obj M, ⊤)) (visible : g.app ⊤ w ≠ 0) :
    let L : Fin 2 → X.Modules := ![M,H]
    letI (j : Fin 2) : Stacks.Ample.IsInvertibleModule X (L j) := by fin_cases j <;> dsimp [L] <;> infer_instance
    intersectionNumber k s i 2 dim.le L = 1 →
      Module.finrank k (globalSectionsOverField k (i ≫ s) ((Scheme.Modules.pullback i).obj M)) ≤ 3 := by
  classical
  intro L total
  letI hL (j : Fin 2) : Stacks.Ample.IsInvertibleModule X (L j) := by
    fin_cases j <;> dsimp [L] <;> infer_instance
  let p := i ≫ s
  letI : IsProper p := inferInstanceAs (IsProper (i ≫ s))
  letI : LocallyOfFiniteType i := @instLocallyOfFiniteTypeOfIsClosedImmersion _ _ i inferInstance
  letI : LocallyOfFiniteType p := locallyOfFiniteType_comp i s
  let G := (Scheme.Modules.pullback i).obj M
  let T := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule Y G := isInvertible_pullbackObj i M
  letI : Stacks.Ample.IsInvertibleModule Y T := isInvertible_pullbackObj i H
  by_contra high
  change ¬ Module.finrank k (globalSectionsOverField k p G) ≤ 3 at high
  have rank : 4 ≤ Module.finrank k (globalSectionsOverField k p G) := by omega
  let U := Stacks.NonvanishingOpen.nonvanishingOpen Y T (g.app ⊤ w)
  letI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, hy, hyClosed⟩ := nonempty_inter_closedPoints
    (show (U : Set Y).Nonempty from ⟨genericPoint Y, fixedGeneric_nonvanishing T _ visible⟩)
    U.isOpen.isLocallyClosed
  let V := (⊤ : Submodule k (globalSectionsOverField k p G))
  have hV : 2 ≤ Module.finrank k V := by simpa [V] using (show 2 ≤ Module.finrank k (globalSectionsOverField k p G) by omega)
  obtain ⟨a, _, ha, ya⟩ := pencilMemberThroughClosedPoint p G V hV y hyClosed
  let t := Stacks.SheafOfModules.sectionsOfTop G (a : Γ(G, ⊤))
  have ht : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top G _
  let C := zeroScheme Y G (t.eval (op ⊤))
  let j := C.subschemeι
  letI : IsClosedImmersion j := IsClosedImmersion.instSubschemeι C
  letI : LocallyOfFiniteType j := @instLocallyOfFiniteTypeOfIsClosedImmersion _ _ j inferInstance
  have reg := isRegularSection_of_eval_top_ne_zero G t (ht.trans_ne ha)
  letI eff : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y G t).2 reg
  let z : C.subscheme := ⟨y, (congrArg (fun b : Γ(G, ⊤) => y ∈ (zeroScheme Y G b).support) ht).mpr ya⟩
  letI : Nonempty C.subscheme := ⟨z⟩
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have dimC := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k p C eff (d := 1) dim
  have slice := intersectionNumber_eq_of_isEffectiveCartierDivisor k s i 1 dim.le L C dimC.le
    (invertibleSheafIsoZeroSchemeOfIsRegularSection G t reg)
  have last : (fun q : Fin 1 => L q.succ) = fun _ => H := by funext q; fin_cases q; rfl
  have deg : intersectionNumber k s (j ≫ i) 1 dimC.le (fun _ => H) = 1 := by
    simpa only [last] using slice.symm.trans total
  have pure (D : irreducibleComponents C.subscheme) : topologicalKrullDim D.val = 1 :=
    fixedCartier_componentDimension p 1 (fun x =>
      (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y p x).symm.trans dim) C eff D
  letI : IsIntegral C.subscheme := integral_of_positive_component_intersections_of_intersection_one
    s (j ≫ i) (cartierCutCohenMacaulay C eff cm) 1 dimC pure (fun _ => H) (by
      intro W
      have suppEq := Stacks.Chow.supp_pushforwardStructureSheaf (j ≫ i)
      have d := W.property.2.2.trans ((congrArg (fun S : Set X => topologicalKrullDim S) suppEq).trans
        ((topologicalKrullDim_range_eq (j ≫ i)).trans dimC))
      exact intersectionNumber_pos k s W.val.subschemeι 1 d (fun _ => H) (fun _ => ample)) deg
  let q := j ≫ p
  letI : LocallyOfFiniteType q := locallyOfFiniteType_comp j p
  letI : IsProper q := inferInstanceAs (IsProper (j ≫ p))
  letI : IsCurve k q := (isCurve_iff k q).2 ⟨{ toIsIntegral := inferInstance }, dimC⟩
  let N := (Scheme.Modules.pullback j).obj G
  let A := (Scheme.Modules.pullback j).obj T
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme A := isInvertible_pullbackObj j T
  have nz : (Scheme.Modules.pullback j).map g ≠ 0 := by
    intro zero
    have h : z ∈ Stacks.NonvanishingOpen.nonvanishingOpen C.subscheme A
        (pullbackGlobalSections j T (g.app ⊤ w)) := by
      rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
      exact hy
    have van : pullbackGlobalSections j T (g.app ⊤ w) = 0 := by
      rw [Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality, zero]
      rfl
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff, van, map_zero] at h
    exact h (Submodule.zero_mem _)
  letI : Stacks.Ample.IsInvertibleModule C.subscheme ((Scheme.Modules.pullback (j ≫ i)).obj H) :=
    isInvertible_pullbackObj _ _
  have degH : invertibleCurveDegree k q dimC.le A = 1 := by
    let E := (Scheme.Modules.pullback (j ≫ i)).obj H
    have baseCongr (p₁ p₂ : C.subscheme ⟶ Spec (.of k)) [IsProper p₁] [IsProper p₂]
        (h : p₁ = p₂) : invertibleCurveDegree k p₁ dimC.le E = invertibleCurveDegree k p₂ dimC.le E := by
      cases h
      rfl
    calc
      invertibleCurveDegree k q dimC.le A = invertibleCurveDegree k q dimC.le E :=
        invertibleCurveDegree_eq_of_iso k q dimC.le ((Scheme.Modules.pullbackComp j i).app H)
      _ = invertibleCurveDegree k ((j ≫ i) ≫ s) dimC.le E :=
        baseCongr q ((j ≫ i) ≫ s) (Category.assoc j i s).symm
      _ = 1 := (intersectionNumber_one_eq_invertibleCurveDegree k s (j ≫ i) dimC.le H).symm.trans deg
  have degree : invertibleCurveDegree k q dimC.le N ≤ 1 :=
    (invertibleCurveDegree_le_of_hom_ne_zero k q dimC.le N A _ nz).trans_eq degH
  have upper := residualCurve_sections_le_two_of_degree_le_one q dimC.le N degree
  have rank' : Module.finrank k (globalSectionsOverField k p G) ≤
      Module.finrank k (globalSectionsOverField k q N) + 1 :=
    residualSections_le_restriction_add_one p G (t.eval (op ⊤)) (ht.trans_ne ha)
  omega

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance quadricsResidualFixedMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A fixed Cartier part in the complete polarization system of an index-two
threefold of degree four has empty support. The equality case is excluded on
the actual residual surface, using its sections and their restriction to a
degree-one integral curve. -/
theorem quadrics_fixedPart_eq_top {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4)
    (B : X.IdealSheafData) [eff : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (M : X.Modules) [hM : Stacks.Ample.IsInvertibleModule X M]
    (iso : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H)
    (f : M ⟶ H) (bij : Function.Bijective (f.app ⊤))
    (product : ∀ a : Γ(M, ⊤), a ≠ 0 → zeroScheme X H (f.app ⊤ a) = B * zeroScheme X M a)
    (free : ∀ P : X.IdealSheafData, IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
      ∃ a : Γ(M, ⊤), pullbackGlobalSections P.subschemeι M a ≠ 0) : B = ⊤ := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s M
  letI := recognitionSectionsFinite s M
  let b := Stacks.Divisors.picardClass B
  let m := X.picardClass M hM
  let h := X.picardClass H hH
  let p := picardIntersection k s (𝟙 X) 3 hd.le
  have split : b + m = h := by
    rw [add_comm]
    exact (Stacks.SheafOfModules.picardClass_schemeTensor X M (Stacks.Divisors.divisorSheaf B) hM _).symm.trans
      ((X.picardClass_eq_iff _ _ _ _).2 ⟨iso⟩)
  have nH := indexTwoSectionCount s hd H ample sq
  rw [cube] at nH
  let f₀ : globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k s H :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).map f)).hom
  have nM : 6 ≤ Module.finrank k (globalSectionsOverField k s M) := by
    have le := LinearMap.finrank_le_finrank_of_surjective (f := f₀) bij.2
    omega
  letI : Nontrivial (globalSectionsOverField k s M) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : globalSectionsOverField k s M)
  let bad : Set X.IdealSheafData := {P | IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2 ∧
    Module.finrank k (LinearMap.range (recognitionRestriction s H P.subschemeι)) ≤ 1}
  have finite : bad.Finite := finite_lowRank_integralSurfaces s hd H ample 5 (by decide)
    (by omega) (by omega)
  obtain ⟨a, ha, avoids, high⟩ := residualSection_highRankComponents s hd H ample 5
    (by decide) (by omega) (by omega) M f bij.2 ⟨v₀,hv₀⟩ free bad finite (fun _ h => ⟨h.1,h.2.1⟩)
  let A := zeroScheme X M a
  let i := A.subschemeι
  let t := Stacks.SheafOfModules.sectionsOfTop M a
  have ht : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M a
  have regular := isRegularSection_of_eval_top_ne_zero M t (ht.trans_ne ha)
  letI eA : Stacks.Divisors.IsEffectiveCartierDivisor A := by
    have effA := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M t).2 regular
    rwa [ht] at effA
  let e : M ≅ Stacks.Divisors.divisorSheaf A := invertibleSheafIsoZeroSchemeOfIsRegularSection M t regular ≪≫
    eqToIso (congrArg (fun x : Γ(M, ⊤) => Stacks.Divisors.divisorSheaf (zeroScheme X M x)) ht)
  have eclass : Stacks.Divisors.picardClass A = m := (X.picardClass_eq_iff _ _ _ _).2 ⟨e.symm⟩
  obtain ⟨x,hx⟩ := fixedRestrictedZero_nonempty_of_rank s M (by omega) a ha
  letI : Nonempty A.subscheme := ⟨⟨x,hx⟩⟩
  have dA := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s A eA (d := 2) hd
  obtain ⟨P, prime, dP, _, inc⟩ := exists_member_surface_through s hd A eA x hx
  letI : IsIntegral P.subscheme := prime
  have rankP := high P prime dP inc
  by_contra hB
  have ne : (B.support : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
    hB ((Scheme.IdealSheafData.support_eq_bot_iff B).mp (SetLike.coe_injective h))
  obtain ⟨v,hv,rv⟩ := fixedCartier_regularSection s hd M ⟨a,ha⟩ free B eff
  have nv : f.app ⊤ v ≠ 0 := fun eq => hv (bij.1 (eq.trans (map_zero (f.app ⊤).hom).symm))
  let T := Stacks.SheafOfModules.sectionsOfTop H (f.app ⊤ v)
  have hT : T.eval (op ⊤) = f.app ⊤ v := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have reg := isRegularSection_of_eval_top_ne_zero H T (hT.trans_ne nv)
  have meetB := generationMemberFactorsMeet s hd H ample sq T reg B (zeroScheme X M v)
    (by rw [hT]; exact product v hv) ne
    ((fixedMeeting_of_restrictionRank s P M rankP v).mono fun _ h => h.2)
  have bm := fixedIntersection_positive_of_regular_restriction s hd H ample B M v rv meetB
  obtain ⟨v',_,rv'⟩ := fixedCartier_regularSection s hd M ⟨a,ha⟩ free A eA
  have meetA := (fixedMeeting_of_restrictionRank s P M rankP v').mono
    (show (P.support : Set X) ∩ (zeroScheme X M v').support ⊆
      (A.support : Set X) ∩ (zeroScheme X M v').support from fun _ h => ⟨inc h.1,h.2⟩)
  have mm := fixedIntersection_positive_of_regular_restriction s hd H ample A M v' rv' meetA
  rw [eclass] at mm
  have one : p ![m,m,h] = 1 := (residualIntersection_four s hd H sq cube b m split
    (fixedDivisor_ampleSquare_positive s hd H ample B ne) bm mm).2.2
  let L : Fin 2 → X.Modules := ![M,H]
  let Q : Fin 3 → X.Modules := ![M,M,H]
  letI hL (j : Fin 2) : Stacks.Ample.IsInvertibleModule X (L j) := by fin_cases j <;> dsimp [L] <;> infer_instance
  letI hQ (j : Fin 3) : Stacks.Ample.IsInvertibleModule X (Q j) := by fin_cases j <;> dsimp [Q] <;> infer_instance
  have coeff : (fun j => X.picardClass (Q j) (hQ j)) = ![m,m,h] := by funext j; fin_cases j <;> rfl
  have tailEq : (fun j : Fin 2 => Q j.succ) = L := by funext j; fin_cases j <;> rfl
  have total : intersectionNumber k s i 2 dA.le L = 1 := by
    have eval := picardIntersection_picardClass k s (𝟙 X) 3 hd.le Q
    have slice := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 hd.le Q A dA.le
      (((Scheme.Modules.pullbackId X).app M) ≪≫ e)
    have combine := eval.trans slice
    change p (fun j => X.picardClass (Q j) (hQ j)) =
      intersectionNumber k s (A.subschemeι ≫ 𝟙 X) 2 dA.le (fun t => Q t.succ) at combine
    rw [coeff] at combine
    have transport (j₁ j₂ : A.subscheme ⟶ X) [IsClosedImmersion j₁] [IsClosedImmersion j₂]
        (U V : Fin 2 → X.Modules) [∀ a, Stacks.Ample.IsInvertibleModule X (U a)]
        [∀ a, Stacks.Ample.IsInvertibleModule X (V a)] (ej : j₁ = j₂) (eL : U = V) :
        intersectionNumber k s j₁ 2 dA.le U = intersectionNumber k s j₂ 2 dA.le V := by
      cases ej
      cases eL
      rfl
    letI (j : Fin 2) : Stacks.Ample.IsInvertibleModule X (Q j.succ) := hQ j.succ
    exact (transport i (A.subschemeι ≫ 𝟙 X) L (fun j => Q j.succ)
      (Category.comp_id A.subschemeι).symm tailEq.symm).trans (combine.symm.trans one)
  have cmX := isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field s)
  have cm := cartierCutCohenMacaulay A eA cmX
  letI : IsIntegral A.subscheme := integral_of_positive_component_intersections_of_intersection_one
    s i cm 2 dA (fixedCartier_componentDimension s 2 (fun y =>
      (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s y).symm.trans hd) A eA)
    L (by
      intro W
      letI : IsIntegral W.val.subscheme := W.property.1
      have suppEq : _root_.SheafOfModules.supp
          ((Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule A.subscheme)) = (A.support : Set X) :=
        (Stacks.Chow.supp_pushforwardStructureSheaf i).trans A.range_subschemeι
      have dw := W.property.2.2.trans ((congrArg (fun S : Set X => topologicalKrullDim S) suppEq).trans
        ((topologicalKrullDim_support_eq A).trans dA))
      have incW := W.property.2.1.trans (subset_of_eq suppEq)
      let G := (Scheme.Modules.pullback W.val.subschemeι).obj M
      letI : Stacks.Ample.IsInvertibleModule W.val.subscheme G := isInvertible_pullbackObj _ _
      letI : G.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (W.val.subschemeι ≫ s) G
      letI := recognitionSectionsFinite (W.val.subschemeι ≫ s) G
      exact residualSurface_mixed_positive s W.val.subschemeι dw M H ample
        ((high W.val W.property.1 dw incW).trans (Submodule.finrank_le _))) total
  have va : pullbackGlobalSections i M a = 0 :=
    (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X M a i).2 ⟨𝟙 _,Category.id_comp _⟩
  have vh : ∃ v : Γ(H, ⊤), pullbackGlobalSections i H v ≠ 0 := by
    by_contra! all
    have eq : recognitionRestriction s H i = 0 := LinearMap.ext fun v =>
      (pullbackGlobalSections_eq_pullbackSectionTop i H v).symm.trans (all v)
    have bound : A ∈ bad := ⟨inferInstance,dA,by
      change Module.finrank k (LinearMap.range (recognitionRestriction s H i)) ≤ 1
      rw [eq, LinearMap.range_zero]
      simp⟩
    exact avoids A bound va
  obtain ⟨z,hz⟩ := vh
  obtain ⟨w,hw⟩ := bij.2 z
  have vis : ((Scheme.Modules.pullback i).map f).app ⊤ (pullbackGlobalSections i M w) ≠ 0 := by
    rw [← Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality, hw]
    exact hz
  have upper := residualSurface_sections_le_three s i dA cm M H ample ((Scheme.Modules.pullback i).map f)
    (pullbackGlobalSections i M w) vis total
  have lower := residualSections_le_restriction_add_one s M a ha
  change Module.finrank k (globalSectionsOverField k s M) ≤
    Module.finrank k (globalSectionsOverField k (i ≫ s) ((Scheme.Modules.pullback i).obj M)) + 1 at lower
  omega

end FanoThreefolds

end
