import FanoThreefolds.NativeGenusBoundNormalLift
import FanoThreefolds.PanelEPointProjAtlasRestrictionCoordinates
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.SpanRestrictInvertible

/-! Reading a section over an affine chart. A rational marked point
gives a maximal ideal with the prescribed ground field as residue
field. Vanishing on a curve and at a mark can both be tested in
the very same coordinate ring. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.ProjectiveFromSections (resT resO resM_smul)
open FanoThreefolds.PanelE.PointProjAtlas (openCoeffHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C S : Scheme.{u}} {U : X.Opens}
    (s : X ⟶ Spec (.of k)) {M : X.Modules}

/-- The linear coordinate map determined by an arbitrary affine frame. -/
def frameMap (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U)) :
    letI := (openCoeffHom s U).hom.toAlgebra
    globalSectionsOverField k s M →ₗ[k] Γ(X,U) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  refine { toFun := fun t => e (resT (L:=M) U t)
           map_add' := fun x y => ?_
           map_smul' := fun c t => ?_ }
  · exact (congrArg e (map_add (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom x y)).trans
      (map_add e _ _)
  · let a : Γ(X,⊤) := (openCoeffHom s ⊤).hom c
    have tri : s.appLE ⊤ ⊤ le_top ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
        s.appLE ⊤ U le_top := s.appLE_map le_top (homOfLE (le_top : U ≤ ⊤)).op
    have eq : (openCoeffHom s U).hom c = resO (le_top : U ≤ ⊤) a :=
      (ConcreteCategory.congr_hom tri ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)).symm
    change e (resT U (a • (show Γ(M,⊤) from t))) = (openCoeffHom s U).hom c * e (resT (L:=M) U t)
    rw [eq]
    exact (congrArg e (resM_smul (le_top : U ≤ ⊤) a (show Γ(M,⊤) from t))).trans
      (map_smul e _ _)

private theorem res_zero [IsIntegral X] [IsLocallyNoetherian X] [hne : Nonempty U]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (t : Γ(L,⊤))
    (van : resT U t = 0) : t = 0 := by
  by_contra nz
  apply Stacks.AlgebraicGeometry.ReflexiveModules.Γgerm_genericPoint_ne_zero_of_ne_zero L nz
  let x := Classical.choice hne
  have mem : genericPoint X ∈ U := (genericPoint_specializes x.val).mem_open U.isOpen x.property
  have eq := L.presheaf.Γgerm_res_apply (i := homOfLE (le_top : U ≤ ⊤)) (genericPoint X) mem t
  exact eq.symm.trans ((congrArg (fun w => L.presheaf.germ U (genericPoint X) mem w) van).trans
    (map_zero _))

variable [Stacks.Ample.IsInvertibleModule X M]

theorem frameMap_injective [IsIntegral X] [IsLocallyNoetherian X] [Nonempty U]
    (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U)) :
    Function.Injective (frameMap s e) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  rw [injective_iff_map_eq_zero]
  intro t ht
  change e (resT (L:=M) U t) = 0 at ht
  exact res_zero (U:=U) M t (e.injective (ht.trans (map_zero e).symm))

theorem frame_on_curve [IsIntegral C] [IsLocallyNoetherian C]
    (i : C ⟶ X) (hU : IsAffineOpen U) {V : C.Opens} [Nonempty V] (hV : IsAffineOpen V)
    (inside : V ≤ i ⁻¹ᵁ U) (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U)) (t : globalSectionsOverField k s M) :
    recognitionRestriction s M i t = 0 ↔ frameMap s e t ∈ RingHom.ker (i.appLE U V inside).hom := by
  letI : M.IsQuasicoherent := isQuasicoherent_of_isInvertible M
  let L := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj i M
  have link : resT V (pullbackGlobalSections i M t) =
      Scheme.Modules.pullbackSection i M U V inside (resT (L:=M) U t) := by
    have top : ⊤ ≤ i ⁻¹ᵁ (⊤ : X.Opens) := by simp
    have vt : V ≤ i ⁻¹ᵁ (⊤ : X.Opens) := by simp
    exact (pullbackSection_res_target i M (le_top : V ≤ ⊤) top vt t).trans
      (pullbackSection_res_source i M (le_top : U ≤ ⊤) vt inside t).symm
  rw [restriction_value]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · exact (pullbackSection_eq_zero_iff_appLE_eq_zero i M hU hV inside e _).mp
      (pullbackSection_eq_zero_of_pullbackGlobalSections_eq_zero i M t h inside)
  · exact res_zero (U:=V) L _ (link.trans
      ((pullbackSection_eq_zero_iff_appLE_eq_zero i M hU hV inside e _).mpr h))

theorem frame_at_point (i : C ⟶ X) (p : S ⟶ C) [IsAffine S]
    (hU : IsAffineOpen U) (inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U)
    (e : Γ(M,U) ≃ₗ[Γ(X,U)] Γ(X,U)) (t : globalSectionsOverField k s M) :
    pullbackGlobalSections p ((Scheme.Modules.pullback i).obj M)
      (recognitionRestriction s M i t) = 0 ↔
      frameMap s e t ∈ RingHom.ker ((p ≫ i).appLE U ⊤ inside).hom := by
  letI : M.IsQuasicoherent := isQuasicoherent_of_isInvertible M
  have top : ⊤ ≤ (p ≫ i) ⁻¹ᵁ (⊤ : X.Opens) := by simp
  have eq : Scheme.Modules.pullbackSection (p ≫ i) M U ⊤ inside (resT (L:=M) U t) =
      pullbackGlobalSections (p ≫ i) M t :=
    pullbackSection_res_source (p ≫ i) M (le_top : U ≤ ⊤) top inside t
  have van := pullbackSection_eq_zero_iff_appLE_eq_zero (p ≫ i) M hU (isAffineOpen_top _)
    inside e (resT (L:=M) U t)
  rw [eq] at van
  rw [restriction_value]
  exact (Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff p i M t).symm.trans van

theorem point_kernel (f : S ⟶ X) [IsIso (f ≫ s)] (inside : ⊤ ≤ f ⁻¹ᵁ U) :
    letI := (openCoeffHom s U).hom.toAlgebra
    let m := RingHom.ker (f.appLE U ⊤ inside).hom
    Function.Surjective (f.appLE U ⊤ inside).hom ∧ m.IsMaximal ∧
    Nonempty ((Γ(X,U) ⧸ m) ≃ₐ[k] k) := by
  letI := (openCoeffHom s U).hom.toAlgebra
  let m := RingHom.ker (f.appLE U ⊤ inside).hom
  let e : CommRingCat.of k ≅ Γ(S,⊤) :=
    (Scheme.ΓSpecIso (.of k)).symm ≪≫ asIso (f ≫ s).appTop
  let g := f.appLE U ⊤ inside
  have tri : openCoeffHom s U ≫ g = e.hom := by
    unfold openCoeffHom g
    rw [Category.assoc,Scheme.Hom.appLE_comp_appLE,appLE_top_top_eq_appTop]
    rfl
  have sur : Function.Surjective g.hom := by
    intro t
    obtain ⟨c,hc⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 t
    exact ⟨(openCoeffHom s U).hom c,(ConcreteCategory.congr_hom tri c).trans hc⟩
  let a : Γ(X,U) →ₐ[k] k := {
    toRingHom := (g ≫ e.inv).hom
    commutes' := fun c => ConcreteCategory.congr_hom
      (show openCoeffHom s U ≫ g ≫ e.inv = 𝟙 _ by rw [← Category.assoc,tri,e.hom_inv_id]) c }
  have sa : Function.Surjective a := fun c => ⟨algebraMap k Γ(X,U) c,a.commutes c⟩
  have ker : m = RingHom.ker a.toRingHom := by
    ext t
    exact (map_eq_zero_iff e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).1).symm
  refine ⟨sur,?_,⟨(Ideal.quotientEquivAlgOfEq k ker).trans
    (Ideal.quotientKerAlgEquivOfSurjective sa)⟩⟩
  change m.IsMaximal
  rw [ker]
  exact RingHom.ker_isMaximal_of_surjective a.toRingHom sa

theorem curve_le_mark (i : C ⟶ X) (p : S ⟶ C) (inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U) :
    RingHom.ker (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom ≤
      RingHom.ker ((p ≫ i).appLE U ⊤ inside).hom := by
  intro a ha
  have eq := Scheme.Hom.appLE_comp_appLE p i U (i ⁻¹ᵁ U) ⊤ le_rfl inside
  have z : (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom a = 0 := ha
  exact (ConcreteCategory.congr_hom eq a).symm.trans
    ((congrArg (p.appLE (i ⁻¹ᵁ U) ⊤ inside).hom z).trans (map_zero _))

end
end FanoThreefolds.PanelE.GenusBound.Ratio
