import FanoThreefolds.GenerationMembers

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

/-- On an integral proper threefold, if the section dimension exceeds the cube
by at least two, only finitely many integral surfaces admit at most one
independent restriction of the given sections. Both ranks use actual sections. -/
theorem finite_lowRank_integralSurfaces {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] (ample : Scheme.Modules.IsAmple X H)
    (r : ℕ) (hr : 0 < r) (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H < (r : ℤ))
    (rank : r < Module.finrank k (globalSectionsOverField k s H)) :
    {P : X.IdealSheafData | IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2 ∧
      Module.finrank k (LinearMap.range (recognitionRestriction s H P.subschemeι)) ≤ 1}.Finite := by
  classical
  let bad : Set X.IdealSheafData := {P | IsIntegral P.subscheme ∧ topologicalKrullDim P.subscheme = 2 ∧
    Module.finrank k (LinearMap.range (recognitionRestriction s H P.subschemeι)) ≤ 1}
  change bad.Finite
  by_contra infinite
  let enum := Set.Infinite.natEmbedding bad infinite
  let P (i : Fin r) := (enum i.val).1
  have data (i : Fin r) : IsIntegral (P i).subscheme ∧ topologicalKrullDim (P i).subscheme = 2 ∧
      Module.finrank k (LinearMap.range (recognitionRestriction s H (P i).subschemeι)) ≤ 1 :=
    (enum i.val).2
  let V := globalSectionsOverField k s H
  letI : H.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s H
  letI : FiniteDimensional k V := recognitionSectionsFinite s H
  let f (i : Fin r) := recognitionRestriction s H (P i).subschemeι
  let g : V →ₗ[k] (∀ i, LinearMap.range (f i)) := LinearMap.pi (fun i => (f i).rangeRestrict)
  have bound : Module.finrank k (∀ i, LinearMap.range (f i)) ≤ r := by
    rw [Module.finrank_pi_fintype]
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => (data i).2.2).trans_eq (by simp)
  have kerNe : LinearMap.ker g ≠ ⊥ := by
    intro eq
    exact (not_le_of_gt rank) ((LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp eq)).trans bound)
  obtain ⟨v,hv,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kerNe
  let t := Stacks.SheafOfModules.sectionsOfTop H (v : Γ(H, ⊤))
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top H v
  let D := zeroScheme X H (t.eval (op ⊤))
  have regular := isRegularSection_of_eval_top_ne_zero H t (ht.trans_ne nonzero)
  letI eff : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 regular
  have factor (i : Fin r) : ∃ j : (P i).subscheme ⟶ D.subscheme, j ≫ D.subschemeι = (P i).subschemeι := by
    have vanish : f i v = 0 := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hv) i)
    apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H _ (P i).subschemeι).mp
    rw [ht]
    exact (pullbackGlobalSections_eq_pullbackSectionTop (P i).subschemeι H v).trans vanish
  let i₀ : Fin r := ⟨0,hr⟩
  letI : IsIntegral (P i₀).subscheme := (data i₀).1
  letI : Nonempty D.subscheme := ⟨(factor i₀).choose (genericPoint (P i₀).subscheme)⟩
  let F := memberStructureModule D
  have dimD : topologicalKrullDim D.subscheme = 2 :=
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D eff (d := 2) hd
  have dimF : topologicalKrullDim (_root_.SheafOfModules.supp F) = 2 := by
    change topologicalKrullDim (_root_.SheafOfModules.supp
      ((Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme))) = 2
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, topologicalKrullDim_range_eq D.subschemeι, dimD]
  let into (i : Fin r) : TopDimIntegralSubscheme F := ⟨P i, (data i).1, by
    change (P i).support.carrier ⊆ _root_.SheafOfModules.supp
      ((Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme))
    rw [Stacks.Chow.supp_pushforwardStructureSheaf, D.range_subschemeι]
    apply Scheme.IdealSheafData.support_antitone
    simpa using (factorsThrough_ideal_iff_ideal_le_ker D (P i).subschemeι).mp (factor i),
    (data i).2.1.trans dimF.symm⟩
  have inj : Function.Injective into := by
    intro i j h
    have eq : P i = P j := congrArg (fun W : TopDimIntegralSubscheme F => W.1) h
    have e : enum i.val = enum j.val := Subtype.ext eq
    exact Fin.ext (enum.injective e)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : (Stacks.Ample.unitModule D.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (D.subschemeι ≫ s)
  letI : F.IsCoherent := isCoherent_pushforward_of_isClosedImmersion D.subschemeι _
  letI : Finite (TopDimIntegralSubscheme F) := finite_topDimIntegralSubscheme k s F
  letI := Fintype.ofFinite (TopDimIntegralSubscheme F)
  let deg (W : TopDimIntegralSubscheme F) := selfIntersectionNumber k s W.1.subschemeι 2
    (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme D.subschemeι dimD W) H
  have each (W : TopDimIntegralSubscheme F) : 0 < Stacks.Chow.sheafMultiplicity F W.genericPt * deg W :=
    mul_pos (sheafMultiplicity_genericPt_pos k s F W)
      (selfIntersectionNumber_pos k s W.1.subschemeι 2 (W.2.2.2.trans dimF) H ample)
  have total := intersectionNumber_eq_sum_topDimComponents k s D.subschemeι 2 dimD
    (fun _ : Fin 2 => H)
  have total' : intersectionNumber k s D.subschemeι 2 dimD.le (fun _ : Fin 2 => H) =
      ∑ᶠ W : TopDimIntegralSubscheme F, Stacks.Chow.sheafMultiplicity F W.genericPt * deg W := by
    simpa only [deg, F, memberStructureModule, selfIntersectionNumber_eq_intersectionNumber] using total
  rw [finsum_eq_sum_of_fintype] at total'
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 hd.le
    (fun _ => H) D dimD.le (((Scheme.Modules.pullbackId X).app H) ≪≫
      invertibleSheafIsoZeroSchemeOfIsRegularSection H t regular)
  have le : (Fintype.card (TopDimIntegralSubscheme F) : ℤ) ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H := by
    calc
      _ = ∑ _W : TopDimIntegralSubscheme F, (1 : ℤ) := by simp
      _ ≤ ∑ W : TopDimIntegralSubscheme F, Stacks.Chow.sheafMultiplicity F W.genericPt * deg W :=
        Finset.sum_le_sum fun W _ => by have positive := each W; omega
      _ = intersectionNumber k s D.subschemeι 2 dimD.le (fun _ : Fin 2 => H) := total'.symm
      _ = _ := by
        rw [selfIntersectionNumber_eq_intersectionNumber]
        simpa only [Category.comp_id] using cut.symm
  have lower := Fintype.card_le_of_injective into inj
  rw [Fintype.card_fin] at lower
  omega

end FanoThreefolds
