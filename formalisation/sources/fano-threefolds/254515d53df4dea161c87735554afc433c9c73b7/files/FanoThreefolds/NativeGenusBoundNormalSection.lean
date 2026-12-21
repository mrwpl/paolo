import FanoThreefolds.NativeGenusBoundNormalExtension
import StacksFrontier.AlgebraicGeometry.Conormal.IdealLift
import StacksFrontier.AlgebraicGeometry.ConormalComparison.IdealSheafComparison

/-! A regular generic normal functional gives a section of the actual
normal sheaf. Its action on a local equation agrees in the function
field with the given functional on the germ of that equation. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic.GenericNormal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {T Y : Scheme.{u}} (f : T ⟶ Y)

abbrev functions (S : Scheme.{u}) : S.Modules := _root_.SheafOfModules.unit S.ringCatSheaf
private abbrev equationsModule : Y.Modules := Stacks.ClosedImmersion.idealSheaf f.toLRSHom.toShHom
private abbrev inclusion : equationsModule f ⟶ functions Y :=
  Stacks.ClosedImmersion.idealSheafι f.toLRSHom.toShHom
private abbrev direct : Y.Modules := (Scheme.Modules.pushforward f).obj (functions T)
private abbrev read (U : Y.Opens) (x : Γ(equationsModule f,U)) : Γ(Y,U) :=
  (inclusion f).val.app (op U) x

private theorem vanishes (U : Y.Opens) (x : Γ(equationsModule f,U)) :
    f.app U (read f U x) = 0 := by
  let t : functions Y ⟶ direct f := _root_.SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have h : inclusion f ≫ t = 0 := kernel.condition t
  exact congrArg (fun q : equationsModule f ⟶ direct f => q.val.app (op U) x) h

private theorem local_lift (U : Y.Opens) (a : Γ(Y,U)) (ha : f.app U a = 0) :
    ∃ x : Γ(equationsModule f,U), read f U x = a :=
  Stacks.ClosedImmersion.exists_idealSheaf_section_of_app_eq_zero f.toLRSHom.toShHom U a ha

variable {f} [IsIntegral T] [QuasiCompact f] (D : GenericNormal f)

private def localMap (reg : D.Regular) (U : Y.Opens) :
    (equationsModule f).val.obj (op U) ⟶ (direct f).val.obj (op U) :=
  ModuleCat.ofHom (X := (equationsModule f).val.obj (op U)) (Y := (direct f).val.obj (op U))
    { toFun := fun x => D.value reg (read f U x) (vanishes f U x)
      map_add' := fun x y => D.value_add reg (vanishes f U x) (vanishes f U y)
        (vanishes f U (x+y)) (map_add ((inclusion f).val.app (op U)).hom x y)
      map_smul' := fun r x => D.value_mul reg (U := U) r (vanishes f U x)
        (vanishes f U (r • x)) (map_smul ((inclusion f).val.app (op U)).hom r x) }

private def morphism (reg : D.Regular) : equationsModule f ⟶ direct f :=
  { val :=
    { app := fun U => D.localMap reg (unop U)
      naturality := by
        intro U V i
        apply ModuleCat.Hom.ext
        ext x
        exact D.value_res reg i.unop (vanishes f (unop U) x)
          (vanishes f (unop V) ((equationsModule f).val.map i x))
          (PresheafOfModules.naturality_apply (inclusion f).val i x) } }

variable [IsImmersion f]

abbrev bundle (i : T ⟶ Y) [IsImmersion i] : T.Modules := Stacks.Conormal.conormalSheaf i

private def comparison (i : T ⟶ Y) [IsImmersion i] :
    (Scheme.Modules.pullback i).obj (equationsModule i) ≅ bundle i :=
  Stacks.Immersion.conormalSheafSelfIso i

/-- A normal section expressed as a functional on the conormal sheaf. -/
def normalMap (reg : D.Regular) : bundle f ⟶ functions T :=
  (comparison f).inv ≫
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ (functions T)).symm
      (D.morphism reg)

private def conormalValue (i : T ⟶ Y) [IsImmersion i] (U : Y.Opens)
    (x : Γ(equationsModule i,U)) : Γ(bundle i,i ⁻¹ᵁ U) :=
  (comparison i).hom.val.app (op (i ⁻¹ᵁ U))
    (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (equationsModule i)).val.app (op U) x)

private theorem normalMap_apply (reg : D.Regular) (U : Y.Opens)
    (x : Γ(equationsModule f,U)) :
    ((D.normalMap reg).val.app (op (f ⁻¹ᵁ U)) (conormalValue f U x) : Γ(T,f ⁻¹ᵁ U)) =
      D.value reg (read f U x) (vanishes f U x) := by
  let M := (Scheme.Modules.pullback f).obj (equationsModule f)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let t : M ⟶ functions T := (adj.homEquiv _ (functions T)).symm (D.morphism reg)
  let z : Γ(M,f ⁻¹ᵁ U) := (adj.unit.app (equationsModule f)).val.app (op U) x
  have e : (comparison f).inv.val.app (op (f ⁻¹ᵁ U)) (conormalValue f U x) = z :=
    congrArg (fun g : M ⟶ M => g.val.app (op (f ⁻¹ᵁ U)) z) (comparison f).hom_inv_id
  have h : adj.unit.app (equationsModule f) ≫ (Scheme.Modules.pushforward f).map t = D.morphism reg :=
    (adj.homEquiv_unit _ _ t).symm.trans ((adj.homEquiv _ _).apply_symm_apply (D.morphism reg))
  exact (congrArg (t.val.app (op (f ⁻¹ᵁ U))) e).trans
    (congrArg (fun g : equationsModule f ⟶ direct f => g.val.app (op U) x) h)

/-- A single local conormal section tests every extended normal direction. -/
theorem test_equation (i : T ⟶ Y) [QuasiCompact i] [IsImmersion i] (U : Y.Opens)
    (a : Γ(Y,U)) (ha : i.app U a = 0) :
    ∃ v : Γ(bundle i,i ⁻¹ᵁ U), ∀ (D : GenericNormal i) (r : D.Regular)
      (h : i (genericPoint T) ∈ U),
      T.presheaf.germ (i ⁻¹ᵁ U) (genericPoint T) h
        ((D.normalMap r).val.app (op (i ⁻¹ᵁ U)) v) =
      D.δ (Y.presheaf.germ U (i (genericPoint T)) h a) := by
  obtain ⟨x,hx⟩ := local_lift i U a ha
  refine ⟨conormalValue i U x,?_⟩
  intro D r h
  exact (congrArg (T.presheaf.germ (i ⁻¹ᵁ U) (genericPoint T) h)
    (D.normalMap_apply r U x)).trans
    ((D.germ_value r _ (vanishes i U x) h).trans
      (congrArg D.δ (congrArg (Y.presheaf.germ U (i (genericPoint T)) h) hx)))

/-- The value in the function field of the contraction with a local section. -/
abbrev atGeneric (E : T.Modules) (d : E ⟶ functions T) (U : T.Opens)
    (h : genericPoint T ∈ U) (v : Γ(E,U)) : T.functionField :=
  T.presheaf.germ U (genericPoint T) h (d.val.app (op U) v)

def IndependentPair (E : T.Modules) (d₀ d₁ : E ⟶ functions T) : Prop :=
  ∃ (U : T.Opens) (h : genericPoint T ∈ U) (v w : Γ(E,U)),
    atGeneric E d₀ U h v * atGeneric E d₁ U h w ≠
      atGeneric E d₁ U h v * atGeneric E d₀ U h w

theorem independent_of_equations (D₀ D₁ : GenericNormal f)
    (r₀ : D₀.Regular) (r₁ : D₁.Regular) (U : Y.Opens) (h : f (genericPoint T) ∈ U)
    (a b : Γ(Y,U)) (ha : f.app U a = 0) (hb : f.app U b = 0)
    (ind : let g := Y.presheaf.germ U (f (genericPoint T)) h
           D₀.δ (g a) * D₁.δ (g b) ≠ D₁.δ (g a) * D₀.δ (g b)) :
    IndependentPair (bundle f) (D₀.normalMap r₀) (D₁.normalMap r₁) := by
  obtain ⟨v,hv⟩ := test_equation f U a ha
  obtain ⟨w,hw⟩ := test_equation f U b hb
  refine ⟨f ⁻¹ᵁ U,h,v,w,?_⟩
  unfold atGeneric
  rw [hv D₀ r₀ h,hw D₁ r₁ h,hv D₁ r₁ h,hw D₀ r₀ h]
  exact ind

end
end FanoThreefolds.PanelE.GenusBound.Conic.GenericNormal
