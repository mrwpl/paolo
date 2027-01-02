import RationalCurves.InvertibleSaturation
import RationalCurves.WedgeStalk
import MiyaokaMori.AlgebraicGeometry.Modules.Stalk.ModuleStalkIso

/-! Factor the exterior map through the generic saturation. A
retraction at a stalk proves that the induced map there is invertible:
its image is a nonzero direct summand of a free rank-one module. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian MiyaokaMori.ExteriorTensorStalk
universe u
namespace RationalCurves.Reflexive
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 3400

theorem retract_line {R D L : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup D] [Module R D] [AddCommGroup L] [Module R L] [Module.Free R L]
    (f : D →ₗ[R] L) (g : L →ₗ[R] D) (h : ∀ x, g (f x) = x)
    (hd : Module.finrank R D = 1) (hl : Module.finrank R L = 1) :
    Function.Bijective f := by
  have hD : Nontrivial D := by
    by_contra! e
    rw [Module.finrank_zero_of_subsingleton] at hd
    exact Nat.zero_ne_one hd
  have hi := Function.LeftInverse.injective h
  obtain ⟨x,hx⟩ := exists_ne (0 : D)
  obtain ⟨v,hv,b⟩ := finrank_eq_one_iff'.mp hl
  obtain ⟨a,ha⟩ := b (f x)
  have hn : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hx (hi (ha.symm.trans (map_zero f).symm))
  have ht : f (g v) = v := by
    apply smul_right_injective L hn
    change a • f (g v) = a • v
    rw [← _root_.map_smul,← _root_.map_smul,ha,h]
  refine ⟨hi,fun y => ?_⟩
  obtain ⟨c,rfl⟩ := b y
  exact ⟨c • g v,by rw [_root_.map_smul,ht]⟩

variable {X : Scheme.{u}} [IsIntegral X] {D E : X.Modules} (f : D ⟶ E)

abbrev image : Submodule X.functionField (E.stalk (genericPoint X)) :=
  LinearMap.range (moduleStalkMap X (genericPoint X) f)

abbrev saturation := genericSaturation E (image f)

def factors (U : X.Opens) : Γ(D,U) →ₗ[Γ(X,U)] Γ(saturation f,U) where
  toFun s := ⟨f.app U s,fun hη =>
    ⟨D.presheaf.germ U _ hη s,moduleStalkMap_germ X _ f U hη s⟩⟩
  map_add' x y := Subtype.ext (map_add (f.app U).hom x y)
  map_smul' a x := Subtype.ext (Hom.app_smul f a x)

def factor : D ⟶ saturation f :=
  MiyaokaMori.DualPullback.homOfLin (factors f)
    (fun h s => Subtype.ext (res_apply f h s))

theorem composite : factor f ≫ genericSaturation.ι E (image f) = f := by
  ext U s
  rfl

theorem factor_at [(saturation f).IsLineBundle] (x : X)
    (h : Module.finrank (X.presheaf.stalk x) (D.presheaf.stalk x) = 1 ∧
      ∃ q, q ∘ₗ moduleStalkMap X x f = LinearMap.id) :
    Function.Bijective (moduleStalkMap X x (factor f)) := by
  obtain ⟨hd,⟨q,hq⟩⟩ := h
  let L := saturation f
  have : L.IsLineBundle := (inferInstance : (saturation f).IsLineBundle)
  have : Module.Free (X.presheaf.stalk x) (L.stalk x) := free_stalk_of_isLineBundle L x
  have : Module.Free (X.presheaf.stalk x) (L.presheaf.stalk x) := free_stalk_of_isLineBundle L x
  have hr := rankAtStalk_eq_one_of_isLineBundle L x
  unfold rankAtStalk at hr
  let := (X.residue x).hom.toAlgebra
  rw [Module.finrank_baseChange] at hr
  refine retract_line _ (q ∘ₗ moduleStalkMap X x (genericSaturation.ι E (image f))) ?_ hd hr
  intro z
  rw [LinearMap.comp_apply, ← moduleStalkMap_comp_apply, composite]
  exact LinearMap.congr_fun hq z

end
end RationalCurves.Reflexive
