import MMP.AlgebraicGeometry.MMP.ConeTheorem.RationalCurveCharP

/-! Deformations of a genus-zero parametrization of negative canonical degree. -/

open CategoryTheory AlgebraicGeometry Limits MMP.Threefold.Resolution
open MMP MMP.Mori MMP.Fourfold Stacks.AlgebraicGeometry.ReflexiveModules

universe u

namespace FanoThreefolds.PanelE.GenusBound.Movable

variable {k : Type u} [Field k]

noncomputable section

def member {C M U : Scheme.{u}} {sC : C ⟶ Spec (.of k)} {sM : M ⟶ Spec (.of k)}
    (F : pullback sC sM ⟶ U) (t : Spec (.of k) ⟶ M) (ht : t ≫ sM = 𝟙 _) : C ⟶ U :=
  pullback.lift (𝟙 C) (sC ≫ t) (by simp [ht]) ≫ F

def evaluation {C M U : Scheme.{u}} {sC : C ⟶ Spec (.of k)} {sM : M ⟶ Spec (.of k)}
    (F : pullback sC sM ⟶ U) (x : Spec (.of k) ⟶ C) (hx : x ≫ sC = 𝟙 _) : M ⟶ U :=
  pullback.lift (sM ≫ x) (𝟙 M) (by simp [hx]) ≫ F

theorem evaluation_comp {C M U : Scheme.{u}} {sC : C ⟶ Spec (.of k)} {sM : M ⟶ Spec (.of k)}
    (F : pullback sC sM ⟶ U) (x : Spec (.of k) ⟶ C) (hx : x ≫ sC = 𝟙 _)
    (t : Spec (.of k) ⟶ M) (ht : t ≫ sM = 𝟙 _) :
    t ≫ evaluation F x hx = x ≫ member F t ht := by
  unfold evaluation member
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, ht, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, hx, Category.id_comp, Category.comp_id]

theorem member_comp {C M U : Scheme.{u}} {sC : C ⟶ Spec (.of k)} {sM : M ⟶ Spec (.of k)}
    {sU : U ⟶ Spec (.of k)} (F : pullback sC sM ⟶ U)
    (hF : F ≫ sU = pullback.fst sC sM ≫ sC)
    (t : Spec (.of k) ⟶ M) (ht : t ≫ sM = 𝟙 _) :
    member F t ht ≫ sU = sC := by
  simp [member, hF]

private theorem map_member {C M U : Scheme.{u}} {sC : C ⟶ Spec (.of k)}
    {sM : M ⟶ Spec (.of k)} (F : pullback sC sM ⟶ U)
    (t : Spec (.of k) ⟶ M) (ht : t ≫ sM = 𝟙 _) :
    pullback.map sC (𝟙 _) sC sM (𝟙 C) t (𝟙 _) (by simp) (by simp [ht]) ≫ F =
      pullback.fst sC (𝟙 _) ≫ member F t ht := by
  have h : pullback.fst sC (𝟙 _) ≫ sC = pullback.snd sC (𝟙 _) :=
    (pullback.condition (f := sC) (g := 𝟙 _)).trans (Category.comp_id _)
  unfold member
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc, pullback.map_snd, pullback.lift_snd, ← h]

variable [IsAlgClosed k]

/-- The tangent determinant computation from RationalCurveCharP, used here
over the original field and before imposing any marked points. -/
theorem tangent_euler
    {C U : Scheme.{u}} (sC : C ⟶ Spec (.of k)) [AlgebraicGeometry.IsCurve k sC]
    [AlgebraicGeometry.IsProjectiveVariety k sC] [Smooth sC]
    (sU : U ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n sU] (f : C ⟶ U) :
    haveI : Stacks.Ample.IsInvertibleModule U (Scheme.Hom.relativeDifferentialForms sU n) :=
      Stacks.Discriminant.isInvertible_relativeDifferentialForms sU n
    ∃ _ : ((Scheme.Modules.pullback f).obj (dualSheaf sU.relativeDifferentials)).IsCoherent,
      eulerCharacteristic k sC ((Scheme.Modules.pullback f).obj
          (dualSheaf sU.relativeDifferentials)) =
        -invertibleCurveDegree k sC (AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one
            (f := sC)).le
          ((Scheme.Modules.pullback f).obj (Scheme.Hom.relativeDifferentialForms sU n)) +
          n * (1 - genus sC) := by
  haveI : Stacks.Ample.IsInvertibleModule U (Scheme.Hom.relativeDifferentialForms sU n) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms sU n
  have hdim := (AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one (f := sC)).le
  set Ω := sU.relativeDifferentials with hΩdef
  haveI hΩ : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} Ω n :=
    Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials sU n
  haveI hD : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (dualSheaf Ω) n :=
    isFiniteLocallyFreeOfRank_dualSheaf Ω n hΩ
  haveI hE : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback f).obj (dualSheaf Ω)) n :=
    AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback f _ n
  haveI hcoh : ((Scheme.Modules.pullback f).obj (dualSheaf Ω)).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k sC _ n
  refine ⟨hcoh, ?_⟩
  rw [MMP.Fourfold.eulerCharacteristic_eq_curveDegree_exteriorPower_add sC _ n]
  congr 1
  -- the two determinant lines on `C`
  set A := (dualSheaf Ω).exteriorPower n with hA
  set B := Ω.exteriorPower n with hB
  haveI hA1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} A 1 := by
    simpa only [Nat.choose_self] using Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower
      (dualSheaf Ω) n n
  haveI hB1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} B 1 := by
    simpa only [Nat.choose_self] using Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower Ω n n
  haveI hfA : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback f).obj A) 1 :=
    AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback f _ 1
  haveI hfB : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback f).obj B) 1 :=
    AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback f _ 1
  haveI hEn : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (((Scheme.Modules.pullback f).obj (dualSheaf Ω)).exteriorPower n) 1 := by
    simpa only [Nat.choose_self] using Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower
      ((Scheme.Modules.pullback f).obj (dualSheaf Ω)) n n
  rw [curveDegree_eq_of_iso k sC hdim 1 (Scheme.Modules.exteriorPowerPullbackIso f _ n).symm]
  -- the determinant pairing on `U`, pulled back to `C`
  haveI := @Stacks.Duality.isIso_detDualPairing U.toTopCat U.sheaf Ω
    (SheafOfModules.algebras _ (dualSheaf Ω)) (SheafOfModules.algebras _ Ω) n hΩ
  let ε := asIso (Stacks.Duality.detDualPairing (SheafOfModules.algebras _ (dualSheaf Ω))
    (SheafOfModules.algebras _ Ω) n)
  let T : C.Modules := ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨C.toRingedSpace.presheaf, C.toRingedSpace.IsSheaf⟩).obj
      ((Scheme.Modules.pullback f).obj A)).obj ((Scheme.Modules.pullback f).obj B)
  haveI hT : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} T (1 * 1) :=
    SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf C ((Scheme.Modules.pullback f).obj A)
      ((Scheme.Modules.pullback f).obj B) 1 1
  let e : T ≅ SheafOfModules.unit C.ringCatSheaf :=
    ((Stacks.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).app (A, B)).symm ≪≫
      (Scheme.Modules.pullback f).mapIso ε ≪≫ Scheme.Modules.pullbackUnitIso f
  have h1 := curveDegree_tensorSheaf_eq_add k sC hdim ((Scheme.Modules.pullback f).obj A)
    ((Scheme.Modules.pullback f).obj B) 1 1
  haveI hO : SheafOfModules.IsCoherent (SheafOfModules.unit C.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k sC
  have h2 : curveDegree k sC hdim T (1 * 1) = 0 := by
    haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
        (SheafOfModules.unit C.ringCatSheaf) (1 * 1) :=
      SheafOfModules.isFiniteLocallyFreeOfRank_unit C
    rw [curveDegree_eq_of_iso k sC hdim (1 * 1) e]
    exact curveDegree_unit_eq_zero k sC hdim
  rw [invertibleCurveDegree_eq_curveDegree_one]
  change curveDegree k sC hdim T (1 * 1) = _ at h1
  have h3 : curveDegree k sC hdim ((Scheme.Modules.pullback f).obj B) 1 =
      curveDegree k sC hdim ((Scheme.Modules.pullback f).obj
        (Scheme.Hom.relativeDifferentialForms sU n)) 1 := rfl
  have key : curveDegree k sC hdim ((Scheme.Modules.pullback f).obj A) 1 +
      curveDegree k sC hdim ((Scheme.Modules.pullback f).obj B) 1 = 0 := by
    rw [← h2, h1]; ring
  rw [h3] at key
  change curveDegree k sC hdim ((Scheme.Modules.pullback f).obj A) 1 =
    -curveDegree k sC hdim ((Scheme.Modules.pullback f).obj
      (Scheme.Hom.relativeDifferentialForms sU n)) 1
  linarith

/-- A genus-zero parametrization of negative canonical degree lies in a family
of local dimension at least four with distinct rational parameters giving distinct maps. -/
theorem family_dimension {C U : Scheme.{u}} (sC : C ⟶ Spec (.of k))
    [AlgebraicGeometry.IsProjectiveVariety k sC] [AlgebraicGeometry.IsCurve k sC] [Smooth sC]
    (sU : U ⟶ Spec (.of k)) [AlgebraicGeometry.IsQuasiProjectiveVariety k sU]
    [SmoothOfRelativeDimension 3 sU] (f : C ⟶ U) (hf : f ≫ sU = sC)
    (gen : genus sC = 0)
    (negative : letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms sU 3;
                invertibleCurveDegree k sC (AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one
                  (f := sC)).le ((Scheme.Modules.pullback f).obj
                    (Scheme.Hom.relativeDifferentialForms sU 3)) < 0) :
    ∃ (M : Scheme.{u}) (sM : M ⟶ Spec (.of k)) (m : Spec (.of k) ⟶ M)
      (F : pullback sC sM ⟶ U) (hm : m ≫ sM = 𝟙 _),
      LocallyOfFiniteType sM ∧ QuasiCompact sM ∧
      F ≫ sU = pullback.fst sC sM ≫ sC ∧ member F m hm = f ∧
      (∀ (t : Spec (.of k) ⟶ M) (ht : t ≫ sM = 𝟙 _), member F t ht = f → t = m) ∧
      (4 : WithBot ℕ∞) ≤ ringKrullDim (M.presheaf.stalk (m.base default)) := by
  haveI := Stacks.Discriminant.isInvertible_relativeDifferentialForms sU 3
  obtain ⟨coh, rr⟩ := tangent_euler sC sU 3 f
  letI := coh
  haveI hO : (SheafOfModules.unit C.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k sC
  let P : Fin 0 → (Spec (.of k) ⟶ C) := Fin.elim0
  obtain ⟨M, sM, m, F, hm, lft, qc, overk, fm, _, hinj, dim⟩ :=
    MMP.Fourfold.exists_fixedMarked_mapFamily_le_ringKrullDim k sC sU (n := 3) f hf P
      (fun i => Fin.elim0 i) (fun {i} => Fin.elim0 i)
  refine ⟨M, sM, m, F, hm, lft, qc, overk, fm, ?_, ?_⟩
  · intro t ht eq
    apply hinj k (𝟙 _) t m ht hm
    rw [map_member F t ht, map_member F m hm, eq]
    exact congrArg (pullback.fst sC (𝟙 _) ≫ ·) fm.symm
  · haveI := GenusOne.isIso_globalSections_of_isAlgClosed sC
    have hga : arithmeticGenus sC = genus sC := by
      rw [arithmeticGenus, eulerCharacteristic_unit_eq_one_sub_genus k sC
        (AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one (f := sC)).le]
      ring
    have large : 4 ≤ (eulerCharacteristic k sC ((Scheme.Modules.pullback f).obj
        (dualSheaf sU.relativeDifferentials)) - (3 : ℤ) * ↑(0 : ℕ) -
        2 * arithmeticGenus sC).toNat := by
      rw [rr, hga, gen]
      simp only [invertibleCurveDegree_eq_curveDegree_one] at negative
      norm_num
      omega
    exact le_trans (by exact_mod_cast large) dim

end

end FanoThreefolds.PanelE.GenusBound.Movable
