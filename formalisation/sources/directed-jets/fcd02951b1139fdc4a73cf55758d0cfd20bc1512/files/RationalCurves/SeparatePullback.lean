import RationalCurves.PulledPairing
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.LocallyFreeQuasicoherent

/-! A pulled field over an arbitrary open is determined by the values
of the pulled-back forms on one affine neighbourhood of its image. -/

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X Y : Scheme.{u}} {V : Y.Opens} {A B : X.Opens} {F : Y.Modules}

theorem affine_ext {M : X.Modules} {s t : Γ(M,A)}
    (h : ∀ (B : X.Opens) (i : B ≤ A), IsAffineOpen B → M.res i s = M.res i t) : s = t := by
  choose W hW hx hA using fun x : A =>
    exists_isAffineOpen_mem_and_subset (x := x.val) (U := A) x.property
  let Q : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
  have hc : A ≤ iSup W := fun x y => Opens.mem_iSup.mpr ⟨⟨x,y⟩,hx ⟨x,y⟩⟩
  exact Q.eq_of_locally_eq' W A (fun x => homOfLE (show W x ≤ A from hA x)) hc
    s t (fun x => h (W x) (hA x) (hW x))

variable (f : X ⟶ Y)

theorem pull_res (a : A ≤ f ⁻¹ᵁ V) (b : B ≤ A) (v : Γ(F,V)) :
    ((Scheme.Modules.pullback f).obj F).res b (pullbackSectionsOn f F V A a v) =
      pullbackSectionsOn f F V B (b.trans a) v :=
  Scheme.Modules.res_res _ b a (along f F V v)

theorem dual_ext_on_pull [F.IsQuasicoherent] (hV : IsAffineOpen V) (a : A ≤ f ⁻¹ᵁ V)
    {φ ψ : Γ(dualSheaf ((Scheme.Modules.pullback f).obj F),A)}
    (h : ∀ v : Γ(F,V), dualPair φ le_rfl (pullbackSectionsOn f F V A a v) =
      dualPair ψ le_rfl (pullbackSectionsOn f F V A a v)) : φ = ψ := by
  have he (B : X.Opens) (b : B ≤ A) (hb : IsAffineOpen B) : dualPair φ b = dualPair ψ b := by
    apply LinearMap.ext
    intro x
    have hx := mem_span_range_pullbackSectionsOn f F hV hb (b.trans a) x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,rfl⟩ := hy
      rw [← pull_res f a b v, dualPair_res φ b le_rfl, dualPair_res ψ b le_rfl, h]
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | smul r v _ hv => rw [_root_.map_smul, _root_.map_smul, hv]
  apply dualSheaf_ext
  intro U u
  apply LinearMap.ext
  intro x
  apply affine_ext (M := SheafOfModules.unit X.ringCatSheaf)
  intro B b hb
  exact (dualPair_res φ b u x).symm.trans (by rw [he B _ hb]; exact dualPair_res ψ b u x)

variable [F.IsLocallyFree] [F.IsFiniteType]

def test (a : A ≤ f ⁻¹ᵁ V) (v : Γ(F,V)) :
    Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A) →ₗ[Γ(X,A)] Γ(X,A) :=
  Pfaffian.pair (dualPull f F).hom (pullbackSectionsOn f F V A a v)

def evaluate (a : A ≤ f ⁻¹ᵁ V) (z : Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A)) :
    Γ(F,V) →ₛₗ[(f.appLE V A a).hom] Γ(X,A) where
  toFun v := test f a v z
  map_add' u v := by
    change dualPair ((dualPull f F).hom.app A z) le_rfl
      (pullbackSectionsOn f F V A a (u+v)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r v := by
    change dualPair ((dualPull f F).hom.app A z) le_rfl
      (pullbackSectionsOn f F V A a (r • v)) = _
    rw [pullbackSectionsOn_smul_native, _root_.map_smul]
    rfl

theorem test_along (a : A ≤ f ⁻¹ᵁ V) (v : Γ(F,V)) (φ : Γ(dualSheaf F,V)) :
    test f a v (pullbackSectionsOn f _ V A a φ) = f.appLE V A a (dualPair φ le_rfl v) :=
  dualPull_pair f φ v a

theorem evaluation_ext (hV : IsAffineOpen V) (a : A ≤ f ⁻¹ᵁ V)
    {x y : Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A)}
    (h : ∀ v, evaluate f a x v = evaluate f a y v) : x = y := by
  have := isQuasicoherent_of_isLocallyFree F
  have hφ : (dualPull f F).hom.app A x = (dualPull f F).hom.app A y :=
    dual_ext_on_pull f hV a h
  apply (ConcreteCategory.bijective_of_isIso ((dualPull f F).hom.app A)).injective
  exact hφ

end
end RationalCurves.Tangent
