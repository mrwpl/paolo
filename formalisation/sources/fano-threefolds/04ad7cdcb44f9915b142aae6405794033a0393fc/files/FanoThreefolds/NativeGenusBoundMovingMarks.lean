import FanoThreefolds.NativeGenusBoundLocalDegree
import FanoThreefolds.NativeGenusBoundThreeTests
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization

/-! A negative pencil confines all deformations to its base locus. -/

open CategoryTheory AlgebraicGeometry Limits

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

variable {k : Type u} [Field k] {C U : Scheme.{u}}

/-- Each section vanishes along a map on which its line bundle has negative degree. -/
theorem negative_in_zero [IsIntegral C] (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (d : topologicalKrullDim C ≤ 1) (g : C ⟶ U)
    (L : U.Modules) [Stacks.Ample.IsInvertibleModule U L]
    (neg : invertibleCurveDegree k sC d ((Scheme.Modules.pullback g).obj L) < 0)
    (a : Γ(L, ⊤)) (x : C) : g x ∈ (zeroScheme U L a).support := by
  let G := (Scheme.Modules.pullback g).obj L
  letI : Stacks.Ample.IsInvertibleModule C G := isInvertible_pullbackObj g L
  have z : pullbackGlobalSections g L a = 0 := by
    by_contra h
    let v := pullbackGlobalSections g L a
    exact neg.not_ge (invertibleCurveDegree_nonneg_of_eval_top_ne_zero k sC d G
      (Stacks.SheafOfModules.sectionsOfTop G v)
      ((Stacks.SheafOfModules.sectionsOfTop_eval_top G v).trans_ne h))
  obtain ⟨u,eq⟩ := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme U L a g).mp z
  rw [← eq]
  exact (u x).2

/-- A scalar equation cutting out the marked point locally on the specified set. -/
def IsolatedOn (B : Set U) (x : U) : Prop :=
  ∃ V : U.Opens, ∃ a : Γ(U, V), x ∈ V ∧ x ∉ U.basicOpen a ∧
    ∀ y ∈ B, y ∈ V → y ∉ U.basicOpen a → y = x

variable [IsAlgClosed k]

private theorem eval_point {M : Scheme.{u}} (sC : C ⟶ Spec (.of k)) [LocallyOfFiniteType sC]
    {sM : M ⟶ Spec (.of k)} (F : pullback sC sM ⟶ U)
    (x : C) (cl : IsClosed ({x} : Set C)) (t : Spec (.of k) ⟶ M) (ht : t ≫ sM = 𝟙 _) :
    evaluation F (pointOfClosedPoint sC x cl) (pointOfClosedPoint_comp sC x cl) (t default) =
      member F t ht x := by
  have h := congrArg (fun g : Spec (.of k) ⟶ U => g default)
    (evaluation_comp F (pointOfClosedPoint sC x cl) (pointOfClosedPoint_comp sC x cl) t ht)
  rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,pointOfClosedPoint_apply] at h
  exact h

/-- A genus-zero map of negative canonical degree cannot be isolated by
three evaluations in a one-dimensional base locus. The degree is unchanged. -/
theorem move_three (sC : C ⟶ Spec (.of k))
    [IsProjectiveVariety k sC] [IsCurve k sC] [Smooth sC]
    (sU : U ⟶ Spec (.of k)) [IsQuasiProjectiveVariety k sU]
    [SmoothOfRelativeDimension 3 sU] (f : C ⟶ U) (hf : f ≫ sU = sC)
    (gen : genus sC = 0)
    (negK : letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms sU 3;
            invertibleCurveDegree k sC (IsCurve.topologicalKrullDim_eq_one (f := sC)).le
              ((Scheme.Modules.pullback f).obj (Scheme.Hom.relativeDifferentialForms sU 3)) < 0)
    (H : U.Modules) [Stacks.Ample.IsInvertibleModule U H]
    (neg : invertibleCurveDegree k sC (IsCurve.topologicalKrullDim_eq_one (f := sC)).le
      ((Scheme.Modules.pullback f).obj H) < 0)
    (B : Set U) (confined : ∀ g : C ⟶ U, g ≫ sU = sC →
      invertibleCurveDegree k sC (IsCurve.topologicalKrullDim_eq_one (f := sC)).le
        ((Scheme.Modules.pullback g).obj H) < 0 → Set.range g ⊆ B)
    (x : Fin 3 → C) (closed : ∀ i, IsClosed ({x i} : Set C))
    (isol : ∀ i, IsolatedOn B (f (x i))) :
    ∃ g : C ⟶ U, g ≫ sU = sC ∧ g ≠ f ∧ Set.range g ⊆ B ∧
      invertibleCurveDegree k sC (IsCurve.topologicalKrullDim_eq_one (f := sC)).le
        ((Scheme.Modules.pullback g).obj H) =
      invertibleCurveDegree k sC (IsCurve.topologicalKrullDim_eq_one (f := sC)).le
        ((Scheme.Modules.pullback f).obj H) ∧ ∀ i, g (x i) = f (x i) := by
  classical
  obtain ⟨M,sM,m,F,hm,O,lft,_,overk,fm,unique,d,mo,degrees⟩ :=
    family_fixed_degree sC sU f hf gen negK H
  letI := lft
  let e (i : Fin 3) := evaluation F (pointOfClosedPoint sC (x i) (closed i))
    (pointOfClosedPoint_comp sC (x i) (closed i))
  have ce (i : Fin 3) : e i (m default) = f (x i) :=
    (eval_point sC F (x i) (closed i) m hm).trans (congrArg (fun h : C ⟶ U => h (x i)) fm)
  choose V a mem van cut using fun i => show
      ∃ V : U.Opens, ∃ a : Γ(U, V), f (x i) ∈ V ∧ f (x i) ∉ U.basicOpen a ∧
        ∀ y ∈ B, y ∈ V → y ∉ U.basicOpen a → y = f (x i) from isol i
  obtain ⟨t,ht,neq,inside,tests⟩ := three_tests sM m hm d O mo e V a
    (fun i => by rw [ce i]; exact mem i) (fun i => by rw [ce i]; exact van i)
  have eq := degrees t ht inside
  have over' := member_comp F overk t ht
  have sub := confined (member F t ht) over' (lt_of_eq_of_lt eq neg)
  refine ⟨member F t ht,over',fun h => neq (unique t ht h),sub,eq,?_⟩
  intro i
  have h := tests i
  have et : e i (t default) = member F t ht (x i) := eval_point sC F (x i) (closed i) t ht
  rw [et] at h
  exact cut i _ (sub ⟨x i,rfl⟩) h.1 h.2

end FanoThreefolds.PanelE.GenusBound.Movable
