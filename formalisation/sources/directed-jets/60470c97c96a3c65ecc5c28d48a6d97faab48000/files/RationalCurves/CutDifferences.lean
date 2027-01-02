import RationalCurves.RestrictSectionTails

/-! Taking one finite difference restricts each sequence to an
ample cut, with the index shifted by one. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable (K : Type u) [Field K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable (hp : IsProjectiveOver K X) (T H : X.Modules) [T.IsLineBundle] [H.IsLineBundle]
    (ht : IsAmple T)

def remove_inverse :
    Scheme.Modules.tensor (Scheme.Modules.tensor (𝟙_ X.Modules) (dual T)) T ≅ (𝟙_ X.Modules) :=
  commute _ _ ≪≫ tensorCongrRightIso T (unitTensorLeftIso (dual T)) ≪≫
    Classical.choice (SheafOfModules.IsLineBundle.tensor_dual_iso T)

include hp ht in
theorem diff_sizes (D : EffectiveCartierDivisor X) (e : D.lineBundle ≅ T) :
    diff (sizes K T (𝟙_ X.Modules)) = shift (sizes K T (cutModule D.idealSheaf)) := by
  have he := congrArg shift (sizes_cut K hp T ht T D e)
  rw [map_add,← sizes_shift K T (Scheme.Modules.tensor (𝟙_ X.Modules) (dual T)),sizes_iso K T (remove_inverse T)] at he
  rw [diff_apply,he,add_sub_cancel_left]

include hp ht in
theorem diff_cost (D : EffectiveCartierDivisor X) (e : D.lineBundle ≅ T) :
    diff (cost K T H (𝟙_ X.Modules)) = shift (cost K T H (cutModule D.idealSheaf)) := by
  have he := congrArg shift (cost_cut K hp T H ht T D e)
  rw [map_add,← cost_shift K T H (Scheme.Modules.tensor (𝟙_ X.Modules) (dual T)),cost_iso K T H (remove_inverse T)] at he
  rw [diff_apply,he,add_sub_cancel_left]

theorem iter_shift (n : ℕ) (u : Tail) : iter n (shift u) = shift (iter n u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ,ih,diff_shift,iter_succ]

theorem Growth.shifted {b : ℤ} {d : ℕ} {u v : Tail} (h : Growth b d u v) :
    Growth b d (shift u) (shift v) := by
  obtain ⟨a,c,hu,hv,hp,hn,hl,hz⟩ := h
  exact ⟨a,c,by rw [iter_shift,hu,shift_fixed],by rw [iter_shift,hv,shift_fixed],hp,hn,hl,hz⟩

end
end RationalCurves.Positivity
