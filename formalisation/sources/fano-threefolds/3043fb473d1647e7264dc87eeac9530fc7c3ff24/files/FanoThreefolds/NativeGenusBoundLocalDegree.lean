import FanoThreefolds.NativeGenusBoundMapFamily

/-! Degree comparison in a family near a chosen parameter.
We use the fibre Euler characteristic calculation for a product from RationalCurveCharP. -/

open CategoryTheory AlgebraicGeometry Limits MMP.Threefold.Resolution
open MMP MMP.Mori

universe u

namespace FanoThreefolds.PanelE.GenusBound.Movable

open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

private theorem isFlatOver_of_isInvertibleModule {X S : Scheme.{u}} (π : X ⟶ S) [Flat π]
    (F : X.Modules) [Stacks.Ample.IsInvertibleModule X F] :
    IsFlatOver π.toLRSHom.toShHom F := by
  have h0 : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.presheaf _ _).mp ‹_›
  have : F.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule F
  have hflf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F :=
    (Stacks.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry F).mp
      (@Stacks.Divisors.isFiniteLocallyFree_of_isInvertible _ F h0)
  obtain ⟨-, hfree⟩ :=
    ((Stacks.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae F).out 4 2).mp hflf
  intro x
  letI := (π.stalkMap x).hom.toAlgebra
  have : Module.Flat (S.presheaf.stalk (π x)) (X.presheaf.stalk x) := Flat.stalkMap π x
  have := hfree x
  letI : Module (S.presheaf.stalk (π x)) (F.presheaf.stalk x) :=
    Module.compHom _ (π.stalkMap x).hom
  have : IsScalarTower (S.presheaf.stalk (π x)) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat (X.presheaf.stalk x) (F.presheaf.stalk x) := Module.Flat.of_free
  exact Module.Flat.trans (S.presheaf.stalk (π x)) (X.presheaf.stalk x) (F.presheaf.stalk x)

variable {k : Type u} [Field k]

/-- The Euler characteristic of an invertible module on `C ×ₖ W`, restricted to the slice
`C × {t}` of a `k`-point `t` of `W`, is the fibre Euler characteristic at `t`. -/
private theorem eulerSum_pullback_lift_eq {C W : Scheme.{u}} (sC : C ⟶ Spec (.of k))
    [IsProper sC] [Flat sC] [LocallyOfFinitePresentation sC] (sW : W ⟶ Spec (.of k))
    (F : (pullback sC sW).Modules) [Stacks.Ample.IsInvertibleModule _ F]
    (t : Spec (.of k) ⟶ W) (ht : t ≫ sW = 𝟙 _) (pt : Spec (.of k)) :
    eulerSum k sC ((Scheme.Modules.pullback
        (pullback.lift (𝟙 C) (sC ≫ t) (by simp [ht]))).obj F) =
      fibreEulerCharacteristic (pullback.snd sC sW) F (t pt) := by
  have hfp : FinitePresentation (pullback.snd sC sW) :=
    ⟨inferInstance, inferInstanceAs (QuasiCompact (pullback.snd sC sW)),
      @IsSeparated.instQuasiSeparated _ _ _ IsProper.toIsSeparated⟩
  have hF : F.IsFinitePresentation :=
    @Stacks.Divisors.isFinitePresentation_of_isInvertible _ F
      ((Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
        _ _ _).mp ‹_›)
  have hflat := isFlatOver_of_isInvertibleModule (pullback.snd sC sW) F
  have hsq : IsPullback (pullback.lift (𝟙 C) (sC ≫ t) (by simp [ht])) sC
      (pullback.snd sC sW) t := by
    have hR : IsPullback (pullback.fst sC sW) (pullback.snd sC sW) sC sW :=
      IsPullback.of_hasPullback sC sW
    have hO : IsPullback (pullback.lift (𝟙 C) (sC ≫ t) (by simp [ht]) ≫ pullback.fst sC sW) sC
        sC (t ≫ sW) := by
      rw [pullback.lift_fst, ht]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    exact IsPullback.of_right hO (pullback.lift_snd _ _ _) hR
  have h := chiDerivedFibre_eq_eulerSum (pullback.snd sC sW) hfp F hF hflat k t _ sC hsq pt
  rw [← h, fibreEulerCharacteristic_eq_chiDerivedFibre _ hfp F hF hflat]

/-- The parameter scheme need not be reduced or connected. -/
theorem degree_near {C W V : Scheme.{u}}
    (sC : C ⟶ Spec (.of k)) [IsProper sC] [Flat sC] [LocallyOfFinitePresentation sC]
    (hC : topologicalKrullDim C ≤ 1) (sW : W ⟶ Spec (.of k))
    (Φ : pullback sC sW ⟶ V) (H : V.Modules) [Stacks.Ample.IsInvertibleModule V H]
    (t : Spec (.of k) ⟶ W) (ht : t ≫ sW = 𝟙 _) :
    ∃ O : W.Opens, t default ∈ O ∧
      ∀ (t' : Spec (.of k) ⟶ W) (ht' : t' ≫ sW = 𝟙 _), t' default ∈ O →
        invertibleCurveDegree k sC hC ((Scheme.Modules.pullback (member Φ t' ht')).obj H) =
          invertibleCurveDegree k sC hC ((Scheme.Modules.pullback (member Φ t ht)).obj H) := by
  let pt : Spec (.of k) := default
  have hfp : FinitePresentation (pullback.snd sC sW) :=
    ⟨inferInstance, inferInstanceAs (QuasiCompact (pullback.snd sC sW)),
      @IsSeparated.instQuasiSeparated _ _ _ IsProper.toIsSeparated⟩
  have hlc (F : (pullback sC sW).Modules) [Stacks.Ample.IsInvertibleModule _ F] :
      IsLocallyConstant (fibreEulerCharacteristic (pullback.snd sC sW) F) :=
    isLocallyConstant_fibreEulerCharacteristic _ hfp F
      (@Stacks.Divisors.isFinitePresentation_of_isInvertible _ F
        ((Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
          _ _ _).mp ‹_›))
      (isFlatOver_of_isInvertibleModule _ F)
  have key : ∀ (s : Spec (.of k) ⟶ W) (hs : s ≫ sW = 𝟙 _),
      invertibleCurveDegree k sC hC ((Scheme.Modules.pullback (member Φ s hs)).obj H) =
        fibreEulerCharacteristic (pullback.snd sC sW) ((Scheme.Modules.pullback Φ).obj H) (s pt) -
          fibreEulerCharacteristic (pullback.snd sC sW)
            (SheafOfModules.unit (pullback sC sW).ringCatSheaf) (s pt) := by
    intro s hs
    haveI hu : Stacks.Ample.IsInvertibleModule _
        (SheafOfModules.unit (pullback sC sW).ringCatSheaf) := inferInstance
    have e1 := eulerSum_pullback_lift_eq sC sW ((Scheme.Modules.pullback Φ).obj H) s hs pt
    have e2 := eulerSum_pullback_lift_eq sC sW
      (SheafOfModules.unit (pullback sC sW).ringCatSheaf) s hs pt
    rw [← e1, ← e2]
    have c1 := eulerSum_congr k sC ((Scheme.Modules.pullbackComp
      (pullback.lift (𝟙 C) (sC ≫ s) (by simp [hs])) Φ).app H)
    have c2 := eulerSum_congr k sC (Scheme.Modules.pullbackUnitIso
      (pullback.lift (f := sC) (g := sW) (𝟙 C) (sC ≫ s) (by simp [hs])))
    refine Eq.trans ?_ (congrArg₂ (· - ·) c1.symm c2.symm)
    rfl
  haveI : Stacks.Ample.IsInvertibleModule _ (SheafOfModules.unit (pullback sC sW).ringCatSheaf) :=
    inferInstance
  let A := fibreEulerCharacteristic (pullback.snd sC sW) ((Scheme.Modules.pullback Φ).obj H)
  let B := fibreEulerCharacteristic (pullback.snd sC sW)
    (SheafOfModules.unit (pullback sC sW).ringCatSheaf)
  have hA : IsLocallyConstant A := hlc ((Scheme.Modules.pullback Φ).obj H)
  have hB : IsLocallyConstant B := hlc (SheafOfModules.unit (pullback sC sW).ringCatSheaf)
  refine ⟨⟨{x | A x = A (t pt)} ∩ {x | B x = B (t pt)},
    (hA.isOpen_fiber _).inter (hB.isOpen_fiber _)⟩, ⟨rfl, rfl⟩, ?_⟩
  intro t' ht' ho
  change A (t' pt) = A (t pt) ∧ B (t' pt) = B (t pt) at ho
  rw [key t' ht', key t ht]
  exact congrArg₂ (· - ·) ho.1 ho.2

/-- Simultaneously fixing degree and the central map imposes no smoothness or
irreducibility condition on its space of deformations. -/
theorem family_fixed_degree [IsAlgClosed k] {C U : Scheme.{u}} (sC : C ⟶ Spec (.of k))
    [AlgebraicGeometry.IsProjectiveVariety k sC] [AlgebraicGeometry.IsCurve k sC] [Smooth sC]
    (sU : U ⟶ Spec (.of k)) [AlgebraicGeometry.IsQuasiProjectiveVariety k sU]
    [SmoothOfRelativeDimension 3 sU] (f : C ⟶ U) (hf : f ≫ sU = sC)
    (gen : genus sC = 0)
    (negative : letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms sU 3;
                invertibleCurveDegree k sC (AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one
                  (f := sC)).le ((Scheme.Modules.pullback f).obj
                    (Scheme.Hom.relativeDifferentialForms sU 3)) < 0)
    (H : U.Modules) [Stacks.Ample.IsInvertibleModule U H] :
    ∃ (M : Scheme.{u}) (sM : M ⟶ Spec (.of k)) (m : Spec (.of k) ⟶ M)
      (F : pullback sC sM ⟶ U) (hm : m ≫ sM = 𝟙 _) (O : M.Opens),
      LocallyOfFiniteType sM ∧ QuasiCompact sM ∧
      F ≫ sU = pullback.fst sC sM ≫ sC ∧ member F m hm = f ∧
      (∀ (t : Spec (.of k) ⟶ M) (ht : t ≫ sM = 𝟙 _), member F t ht = f → t = m) ∧
      (4 : WithBot ℕ∞) ≤ ringKrullDim (M.presheaf.stalk (m.base default)) ∧
      m default ∈ O ∧
      ∀ (t : Spec (.of k) ⟶ M) (ht : t ≫ sM = 𝟙 _), t default ∈ O →
        invertibleCurveDegree k sC (AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one
          (f := sC)).le ((Scheme.Modules.pullback (member F t ht)).obj H) =
        invertibleCurveDegree k sC (AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one
          (f := sC)).le ((Scheme.Modules.pullback f).obj H) := by
  obtain ⟨M,sM,m,F,hm,lft,qc,overk,fm,hinj,d⟩ := family_dimension sC sU f hf gen negative
  obtain ⟨O,mo,degrees⟩ := degree_near sC
    (AlgebraicGeometry.IsCurve.topologicalKrullDim_eq_one (f := sC)).le sM F H m hm
  refine ⟨M,sM,m,F,hm,O,lft,qc,overk,fm,hinj,d,mo,?_⟩
  intro t ht toO
  have eq := degrees t ht toO
  rw [fm] at eq
  exact eq

end FanoThreefolds.PanelE.GenusBound.Movable
