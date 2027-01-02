import RationalCurves.ScaledDegreeTests
import RationalCurves.BigOnIntegralSupports

/-! If the prospective difference is ample on all proper integral
closed subschemes, total cost yields ampleness on the ambient space. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable [IsIntegral X]

theorem ample_pole (hp : IsProjectiveOver K X) (d : ℕ) (hd : topologicalKrullDim X = d)
    (A T H : X.Modules) [A.IsLineBundle] [T.IsLineBundle] [H.IsLineBundle]
    (ht : IsAmple T) (hh : IsAmple H) (e : Scheme.Modules.tensor A H ≅ T)
    (b : ℤ) (hb : (d : ℤ) < b) (w : Tests K T H b)
    (ha : ∀ y : X, genericPoint X ∉ closure {y} →
      IsAmple ((Scheme.Modules.pullback (X.pointClosureι y)).obj A)) : IsAmple A := by
  have := ((isProjectiveOver_iff_isProper_and_isAmple K X).mp hp).1
  obtain ⟨m,hm,ft,fh⟩ := common_power T H ht hh
  have ht' := ample_power T m hm ht
  have hh' := ample_power H m hm hh
  obtain ⟨n,hn,s,hs⟩ := gain K hp _ _ _ ht' hh' ft fh (multiple_drop A e m)
    b (w.power m) d hd hb
  let v : difference (tensorPow A m) (tensorPow H m) n ≅ difference A (tensorPow H m) (m*n) :=
    tensorCongrRightIso _ (tensorPowMulIso A m n)
  let t := v.hom.app ⊤ s
  have hne : t ≠ 0 := by
    intro h
    apply hs
    have h' : v.inv.app ⊤ (v.hom.app ⊤ s) = s := by
      change (v.hom ≫ v.inv).app ⊤ s = s
      rw [v.hom_inv_id]
      rfl
    exact h'.symm.trans ((congrArg (fun x => v.inv.app ⊤ x) h).trans (by simp))
  exact ample_of_section (X ↘ Spec (CommRingCat.of K)) A _ hh' ha _ (Nat.mul_pos hm hn) t hne

end
end RationalCurves.Positivity
