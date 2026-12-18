import FanoThreefolds.NativeGenusBoundNormalLift
import FanoThreefolds.DegreeOneCurvePoint
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Cohomological
import StacksFrontier.AlgebraicGeometry.EulerCharIso.SchemeIsoDegree
import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
import StacksFrontier.AlgebraicGeometry.Perfect.BottomRankStratum

/-! A nonzero member of a pencil of degree one cuts out a rational
point. For a bundle of rank n the space of sections modulo the
ones divisible by the pencil member has dimension at most n. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Module Opposite
open Stacks.SheafOfModules (sectionsOfTop sectionsOfTop_eval_top)

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance pencilPointTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {C : Scheme.{u}}

private theorem rank_spec (M : (Spec (.of k)).Modules) (n : ℕ)
    [h : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M n] :
    finrank k (globalSectionsOverField k (𝟙 (Spec (.of k))) M) = n := by
  have eq : globalSectionsOverField k (𝟙 (Spec (.of k))) M = moduleSpecΓFunctor.obj M := by
    unfold globalSectionsOverField
    rw [appLE_top_top_eq_appTop,Scheme.Hom.id_appTop,Category.comp_id]
    rfl
  rw [eq]
  exact BottomRankStratum.finrank_moduleSpecΓ_eq_of_isFiniteLocallyFreeOfRank
    (R := .of k) (Field.toIsField k) M n h

theorem rank_at_point (p : C ⟶ Spec (.of k)) [IsIso p] (E : C.Modules)
    (n : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E n] :
    finrank k (globalSectionsOverField k p E) = n := by
  let A := (Scheme.Modules.pullback (inv p)).obj E
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} A n :=
    isFiniteLocallyFreeOfRank_pullback (inv p) E n
  have h := finrank_cohomologyOverField_pullback k (inv p) p E 0
  rw [IsIso.inv_hom_id] at h
  exact (finrank_globalSectionsOverField k p E).trans (h.symm.trans
    ((finrank_globalSectionsOverField k (𝟙 (Spec (.of k))) A).symm.trans (rank_spec A n)))

private theorem quotient_bound {U : Type v} [AddCommGroup U] [Module k U]
    {V : Type w} [AddCommGroup V] [Module k V]
    (J : Submodule k U) (f : U →ₗ[k] V) (ker : ∀ w, w ∈ J ↔ f w = 0)
    (n : ℕ) (pos : 0 < n) (rank : finrank k V = n) :
    finrank k (U ⧸ J) ≤ n := by
  letI : FiniteDimensional k V := Module.finite_of_finrank_pos (R:=k) (M:=V) (by rw [rank]; exact pos)
  have eq : J = LinearMap.ker f := Submodule.ext (fun w => (ker w).trans LinearMap.mem_ker.symm)
  rw [eq,f.quotKerEquivRange.finrank_eq]
  exact (LinearMap.range f).finrank_le.trans_eq rank

theorem rank_twist (E L : C.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E n]
    [Stacks.Ample.IsInvertibleModule C L] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (Scheme.Modules.tensorObj E L) n := by
  letI := AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible C L
  exact mul_one n ▸ SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf C E L n 1

variable (s : C ⟶ Spec (.of k)) (Q : C.Modules) [Stacks.Ample.IsInvertibleModule C Q]

private abbrev dualQ : C.Modules :=
  Stacks.SheafOfModules.dualSheaf C.presheaf C.ringCatSheaf.property Q

private theorem dualQ_inv : Stacks.Ample.IsInvertibleModule C (dualQ Q) := by
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 Q :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ Q).2 (recognitionDivisorInvertible C Q)
  exact (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf C.presheaf
    C.ringCatSheaf.2 Q).toAlgebraicGeometry

/-- Inverse twist of a vector bundle by the pencil. -/
abbrev previousTwist (E : C.Modules) : C.Modules := E ⊗ dualQ Q

private def undoTwist (E : C.Modules) : previousTwist Q E ⊗ Q ≅ E := by
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 Q :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ Q).2 (recognitionDivisorInvertible C Q)
  let ev : dualQ Q ⊗ Q ≅ 𝟙_ C.Modules :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation C.presheaf C.ringCatSheaf.2 Q)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation C.presheaf C.ringCatSheaf.2 Q)
  exact (α_ E (dualQ Q) Q) ≪≫ whiskerLeftIso E ev ≪≫ ρ_ E

def degreeOnePencil (E : C.Modules) :
    globalSectionsOverField k s Q →ₗ[k]
      globalSectionsOverField k s (previousTwist Q E) →ₗ[k] globalSectionsOverField k s E :=
  bundlePencil s (undoTwist Q E)

variable [IsIntegral C] [IsProper s] (d : topologicalKrullDim C ≤ 1)

theorem pencil_point (deg : invertibleCurveDegree k s d Q = 1)
    (a : globalSectionsOverField k s Q) (ne : a ≠ 0) :
    IsIso ((zeroScheme C Q a).subschemeι ≫ s) := by
  let t := sectionsOfTop Q a
  have eq : t.eval (op ⊤) = a := sectionsOfTop_eval_top Q a
  have h := DegreeOnePreparation.isIso_zeroScheme_of_invertibleCurveDegree_one
    s d Q t (eq.trans_ne ne) deg
  rw [eq] at h
  exact h

/-- The same pencil tests vanishing for both the hyperplane
sections and the twisted conormal sections. -/
theorem pencil_point_rank (deg : invertibleCurveDegree k s d Q = 1)
    (E : C.Modules) (n : ℕ) (pos : 0 < n)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E n]
    (a : globalSectionsOverField k s Q) (ne : a ≠ 0) :
    let p := (zeroScheme C Q a).subschemeι
    let A := degreeOnePencil s Q E a
    Function.Injective A ∧ finrank k (globalSectionsOverField k s E ⧸ LinearMap.range A) ≤ n ∧
    ∀ w, w ∈ LinearMap.range A ↔ pullbackGlobalSections p E w = 0 := by
  intro p A
  letI : IsIso (p ≫ s) := pencil_point s Q d deg a ne
  letI : Stacks.Ample.IsInvertibleModule C (dualQ Q) := dualQ_inv Q
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (previousTwist Q E) n :=
    rank_twist E (dualQ Q) n
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} ((Scheme.Modules.pullback p).obj E) n :=
    isFiniteLocallyFreeOfRank_pullback p E n
  obtain ⟨inj,ker⟩ := bundlePencil_exact s (n:=n) (undoTwist Q E) a ne
  refine ⟨inj,quotient_bound (LinearMap.range A) (recognitionRestriction s E p) ?_ n pos
    (rank_at_point (p ≫ s) _ n),ker⟩
  intro w
  rw [restriction_value]
  exact ker w

end
end FanoThreefolds.PanelE.GenusBound.Ratio
