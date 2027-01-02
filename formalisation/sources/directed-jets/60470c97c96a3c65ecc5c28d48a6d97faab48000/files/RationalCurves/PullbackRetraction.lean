import RationalCurves.CoefficientExtension

/-! Retraction of the pulled-back distribution in a split chart.
It is computed by evaluating the pulled-back coframe. -/

open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {V F : Y.Modules} [F.IsLocallyFree] [F.IsFiniteType]
  {i : V ⟶ dualSheaf F} {U W : Y.Opens} {A : X.Opens} {d : ℕ}
  (a : A ≤ f ⁻¹ᵁ W) (c : SplitFrame i U d) (hu : W ≤ U)

def projected : Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A) →ₗ[Γ(X,A)]
    Γ((Scheme.Modules.pullback f).obj V,A) :=
  ∑ j, (test f a (F.res hu (c.coframe j))).smulRight
    (pullbackSectionsOn f V W A a (c.fields.basis W hu j))

theorem projected_eq (z : Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A)) :
    projected f a c hu z = reconstruct f a c hu z := by
  simp only [projected, LinearMap.sum_apply, LinearMap.smulRight_apply]
  rfl

theorem app_inj {M N : X.Modules} (g : M ⟶ N) [Mono g] (U : X.Opens) :
    Function.Injective (g.app U) := by
  have : Mono g.val :=
    @CategoryTheory.Functor.map_mono _ _ _ _ (SheafOfModules.forget _) inferInstance _ _ g ‹_›
  exact fun _ _ h => PresheafOfModules.injective_of_mono g.val (op U) h

theorem reconstruction_on (z : Γ((Scheme.Modules.pullback f).obj (dualSheaf F),A))
    (hW : IsAffineOpen W)
    (hz : ∀ x : Γ(F,W), (transpose i).app W x = 0 → evaluate f a z x = 0) :
    ((Scheme.Modules.pullback f).map i).app A (projected f a c hu z) = z := by
  rw [projected_eq]
  apply evaluation_ext f hW a
  intro x
  refine (test_reconstruct f a c hu z x).trans ?_
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hz
  rw [map_sub,c.lift_spec,sub_self]

theorem projected_retract [V.IsQuasicoherent] [Mono ((Scheme.Modules.pullback f).map i)]
    (hW : IsAffineOpen W) (hA : IsAffineOpen A)
    (v : Γ((Scheme.Modules.pullback f).obj V,A)) :
    projected f a c hu (((Scheme.Modules.pullback f).map i).app A v) = v := by
  apply app_inj ((Scheme.Modules.pullback f).map i) A
  exact reconstruction_on f a c hu _ hW (test_of_image f a hW hA v)

end
end RationalCurves.Tangent
