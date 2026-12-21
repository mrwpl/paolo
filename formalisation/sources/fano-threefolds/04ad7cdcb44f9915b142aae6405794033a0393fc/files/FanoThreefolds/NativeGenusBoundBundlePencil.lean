import FanoThreefolds.RecognitionSectionsMember
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TwistActionLinear
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
import StacksFrontier.AlgebraicGeometry.FiberRank.Basic
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
import StacksFrontier.AlgebraicGeometry.InvertibleLocallyFree.Basic
import StacksFrontier.AlgebraicGeometry.Modules.SectionsLeftExact

/-! Division by a pencil member for a finite locally free module.
The same bilinear map is used for the restricted hyperplane sections
and for the twisted conormal bundle of the curve. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.SheafOfModules (sectionsOfTop sectionsOfTop_eval_top tensorSectionsAt)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance pencilTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (F L : X.Modules)

private def timesSection (t : L.sections) : F ⟶ F ⊗ L :=
  (ρ_ F).inv ≫ F ◁ L.unitHomEquiv.symm t

private theorem section_factor (t : L.sections) (v : Γ(F,⊤)) :
    (timesSection F L t).app ⊤ v =
      tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op ⊤) F L v (t.eval (op ⊤)) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let a : Γ(O,⊤) := (1 : Γ(X,⊤))
  let q := tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op ⊤) F O v a
  have r : (ρ_ F).hom.val.app (op ⊤) q = v :=
    Stacks.SheafOfModules.tensorSections_rightUnitorAt X.sheaf.obj X.ringCatSheaf.property
      (op ⊤) F v
  have qv : (ρ_ F).inv.val.app (op ⊤) v = q :=
    (congrArg (fun z : Γ(F,⊤) => (ρ_ F).inv.val.app (op ⊤) z) r.symm).trans
      (congrArg (fun m : F ⊗ O ⟶ F ⊗ O => m.val.app (op ⊤) q) (ρ_ F).hom_inv_id)
  have t1 : (L.unitHomEquiv.symm t).val.app (op ⊤) a = t.eval (op ⊤) := by
    rw [show (L.unitHomEquiv.symm t).val.app (op ⊤) a =
      (1 : Γ(X,⊤)) • L.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op
        (t.eval (op ⊤)) from Scheme.Modules.unitHomEquiv_symm_app_apply L t ⊤ 1,one_smul]
    exact L.presheaf.map_id_apply _ _
  change (F ◁ L.unitHomEquiv.symm t).val.app (op ⊤)
    ((ρ_ F).inv.val.app (op ⊤) v) = _
  rw [qv]
  refine (congrArg (fun m : F ⊗ O ⟶ F ⊗ L => m.val.app (op ⊤) q)
    (MonoidalCategory.id_tensorHom F (L.unitHomEquiv.symm t)).symm).trans ?_
  exact (Stacks.SheafOfModules.tensorSections_tensorMapAt X.sheaf.obj
    X.ringCatSheaf.property (op ⊤) F F O L (𝟙 F) (L.unitHomEquiv.symm t) v a).trans
      (congrArg (tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op ⊤) F L v) t1)

private def sectionArrow (t : globalSectionsOverField k s L) :
    globalSectionsOverField k s F →ₗ[k] globalSectionsOverField k s (F ⊗ L) :=
  (globalSectionsOverFieldMap k s (timesSection F L (sectionsOfTop L t))).hom

private theorem sectionArrow_apply (t : globalSectionsOverField k s L)
    (v : globalSectionsOverField k s F) :
    sectionArrow s F L t v =
      tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op ⊤) F L v t :=
  (section_factor F L (sectionsOfTop L t) v).trans
    (congrArg (tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op ⊤) F L v)
      (sectionsOfTop_eval_top L t))

def sectionPencil : globalSectionsOverField k s L →ₗ[k] globalSectionsOverField k s F →ₗ[k]
    globalSectionsOverField k s (F ⊗ L) where
  toFun := sectionArrow s F L
  map_add' x y := by
    apply LinearMap.ext
    intro w
    rw [LinearMap.add_apply,sectionArrow_apply,sectionArrow_apply,sectionArrow_apply]
    exact Stacks.SheafOfModules.TwistAction.tensorSectionsAt_add_right X.sheaf.obj
      X.ringCatSheaf.property (op ⊤) F L w x y
  map_smul' c x := by
    apply LinearMap.ext
    intro w
    change sectionArrow s F L (c • x) w = c • sectionArrow s F L x w
    rw [sectionArrow_apply,sectionArrow_apply]
    exact Stacks.TwistActionLinear.tensorSectionsAt_smul_right X.sheaf.obj
      X.ringCatSheaf.property (op ⊤) F L (((Scheme.ΓSpecIso (.of k)).inv ≫
        s.appLE ⊤ ⊤ le_top).hom c) w x

private theorem free_preserves {n : ℕ}
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} F n] :
    PreservesFiniteLimits (tensorLeft F) := by
  letI : Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{u,u,u} (R := X.ringCatSheaf) F :=
    Stacks.InvertibleLocallyFree.finiteLocallyFree_isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank
      X.sheaf.obj X.ringCatSheaf.property F n
  have flat := Scheme.Modules.isFlat_of_isFiniteLocallyFree F
  let c := Stacks.SheafOfModules.Invertible.tensorLeftIsoTensorRight
    X.sheaf.obj X.ringCatSheaf.property F
  exact @preservesFiniteLimits_of_natIso _ _ _ _ _ _ c.symm flat.1

variable [IsIntegral X] [Stacks.Ample.IsInvertibleModule X L]

private theorem timesSection_mono {n : ℕ} [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} F n]
    (t : L.sections) (ne : t.eval (op ⊤) ≠ 0) : Mono (timesSection F L t) := by
  letI : PreservesFiniteLimits (tensorLeft F) := free_preserves F (n:=n)
  letI : Mono (L.unitHomEquiv.symm t) := isRegularSection_of_eval_top_ne_zero L t ne
  letI : Mono (F ◁ L.unitHomEquiv.symm t) := (tensorLeft F).map_mono (L.unitHomEquiv.symm t)
  unfold timesSection
  infer_instance

/-- Multiplication by a nonzero member of an invertible system is
injective on sections of a vector bundle. Its image is exactly the
sections vanishing on the corresponding closed subscheme. -/
theorem sectionPencil_exact {n : ℕ} [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} F n]
    (a : globalSectionsOverField k s L) (ne : a ≠ 0) :
    let i := (zeroScheme X L a).subschemeι
    Function.Injective (sectionPencil s F L a) ∧
      ∀ b, b ∈ LinearMap.range (sectionPencil s F L a) ↔
        pullbackGlobalSections i (F ⊗ L) b = 0 := by
  let t := sectionsOfTop L a
  have ev : t.eval (op ⊤) = a := sectionsOfTop_eval_top L a
  let i := (zeroScheme X L (t.eval (op ⊤))).subschemeι
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (F ⊗ L)
  let f := timesSection F L t
  letI : Mono f := timesSection_mono F L (n:=n) t (ev.trans_ne ne)
  obtain ⟨e,he⟩ := exists_cokernelIso_unit_zeroScheme_twist' X L t F
  obtain ⟨w,seq⟩ := ShortComplex.shortExact_of_cokernelIso f inferInstance (g:=g) e he
  refine ⟨Stacks.AlgebraicGeometry.Modules.injective_app_of_mono f ⊤,fun b => ?_⟩
  have same : (zeroScheme X L a) = zeroScheme X L (t.eval (op ⊤)) :=
    congrArg (zeroScheme X L) ev.symm
  rw [same,pullbackGlobalSections_eq_unit]
  change (∃ v : globalSectionsOverField k s F, f.app ⊤ v = b) ↔ g.app ⊤ b = 0
  constructor
  · rintro ⟨v,rfl⟩
    exact congrArg (fun h : F ⟶ (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj (F ⊗ L)) => h.app ⊤ v) w
  · exact Stacks.AlgebraicGeometry.Modules.exists_app_eq_of_exact f g w seq.exact ⊤ b

end
end FanoThreefolds.PanelE.GenusBound.Ratio
