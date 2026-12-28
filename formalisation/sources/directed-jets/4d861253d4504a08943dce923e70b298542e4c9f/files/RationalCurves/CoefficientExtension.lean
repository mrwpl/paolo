import RationalCurves.SeparatePullback
import RationalCurves.AdaptedFrames

/-! Testing membership in the pulled-back image by the annihilating
forms. This works on a test scheme including nonreduced schemes. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {V F : Y.Modules} [F.IsLocallyFree] [F.IsFiniteType]
  {i : V ⟶ dualSheaf F} {U W : Y.Opens} {A : X.Opens} {d : ℕ}
  (a : A ≤ f ⁻¹ᵁ W)

theorem test_basis (v : Γ(V,W)) (x : Γ(F,W)) :
    test f a x (((Scheme.Modules.pullback f).map i).app A (pullbackSectionsOn f V W A a v)) =
      (f.appLE W A a).hom (dualPair ((transpose i).app W x) le_rfl v) := by
  rw [pull_map, test_along]
  change (f.appLE W A a) _ =
    (f.appLE W A a).hom (dualPair (i.app W v) le_rfl (F.res le_rfl x))
  rw [F.res_self]

theorem test_of_image [V.IsQuasicoherent] (hW : IsAffineOpen W) (hA : IsAffineOpen A)
    (v : Γ((Scheme.Modules.pullback f).obj V,A)) (x : Γ(F,W)) (hx : (transpose i).app W x = 0) :
    test f a x (((Scheme.Modules.pullback f).map i).app A v) = 0 := by
  have hv := mem_span_range_pullbackSectionsOn f V hW hA a v
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl⟩ := hy
    rw [test_basis,hx]
    exact map_zero (f.appLE W A a).hom
  | zero => rw [map_zero, map_zero]
  | add u v _ _ h k => rw [map_add, map_add, h, k, zero_add]
  | smul r v _ h => rw [Scheme.Modules.Hom.app_smul, _root_.map_smul, h, smul_zero]

variable (c : SplitFrame i U d) (hu : W ≤ U)

def reconstruct (z : Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A)) :
    Γ((Scheme.Modules.pullback f).obj V,A) :=
  ∑ j, evaluate f a z (F.res hu (c.coframe j)) •
    pullbackSectionsOn f V W A a (c.fields.basis W hu j)

theorem test_reconstruct (z : Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A))
    (x : Γ(F,W)) :
    test f a x (((Scheme.Modules.pullback f).map i).app A (reconstruct f a c hu z)) =
      evaluate f a z (c.lift hu ((transpose i).app W x)) := by
  unfold reconstruct SplitFrame.lift
  rw [map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Scheme.Modules.Hom.app_smul, _root_.map_smul, test_basis, map_smulₛₗ, smul_eq_mul, smul_eq_mul,
    mul_comm]

include c hu in
theorem field_iff [V.IsQuasicoherent] (hW : IsAffineOpen W) (hA : IsAffineOpen A)
    (z : Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A)) :
    (∃ v, ((Scheme.Modules.pullback f).map i).app A v = z) ↔
    ∀ x : Γ(F,W), (transpose i).app W x = 0 → evaluate f a z x = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    exact test_of_image f a hW hA v
  · intro h
    refine ⟨reconstruct f a c hu z,evaluation_ext f hW a ?_⟩
    intro x
    refine (test_reconstruct f a c hu z x).trans ?_
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply h
    rw [map_sub,c.lift_spec,sub_self]

end
end RationalCurves.Tangent
