import RationalCurves.InverseSlices

/-! At most the sections on the cut are lost by imposing one copy of H.
We do not assume a restriction surjective at every twist. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open MiyaokaMori.CoherentDevissage
variable (K : Type u) [Field K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable (hp : IsProjectiveOver K X) (H : X.Modules) [H.IsLineBundle]
  (D : EffectiveCartierDivisor X) (e : D.lineBundle ≅ H)

include hp e in
theorem one_cost (M : X.Modules) [M.IsLineBundle] :
    count K M ≤ count K (Scheme.Modules.tensor M (dual H)) +
      count K (Scheme.Modules.tensor (cutModule D.idealSheaf) M) := by
  obtain ⟨S,hS,h₁,h₂,h₃⟩ := cut_sequence D
  have hcoh : S.X₂.IsCoherent := h₂.symm ▸ coherent_unit (X := X)
  have q : S.X₃ ≅ cutModule D.idealSheaf := eqToIso h₃ ≪≫ restriction_iso D.idealSheaf
  have hQ := cut_coherent D.idealSheaf
  have : S.X₃.IsCoherent := isCoherent_of_iso q.symm
  have h := count_tensor_bound K hp M hS
  let u : dual D.lineBundle ≅ dual H := moduleSheafDualIso e.symm
  let v : S.X₁ ≅ dual H := eqToIso h₁ ≪≫ unitTensorLeftIso _ ≪≫ u
  rwa [count_iso K (tensorCongrLeftIso (eqToIso h₂) M ≪≫ unitTensorLeftIso M),
    count_iso K (tensorCongrLeftIso v M ≪≫ commute _ _),
    count_iso K (tensorCongrLeftIso q M)] at h

variable [Infinite K] (hf : Free H)

include hp e hf in
theorem all_costs (M : X.Modules) [M.IsLineBundle] (m : ℕ) :
    count K M ≤ count K (fall H M m) +
      m * count K (Scheme.Modules.tensor (cutModule D.idealSheaf) M) := by
  let Q := cutModule D.idealSheaf
  induction m with
  | zero => rw [count_iso K (fall_zero H M)]; simp
  | succ m ih =>
    have := cut_coherent D.idealSheaf
    have := coherent_twist M Q
    have h := one_cost K hp H D e (fall H M m)
    have hl := fall_le H (Scheme.Modules.tensor Q M) K hp hf m
    rw [count_iso K (tensorAssocIso Q M (tensorPow (dual H) m))] at hl
    rw [count_iso K (fall_succ H M m),Nat.cast_succ,add_mul,one_mul]
    simp only [fall,Q] at h ih hl ⊢
    omega

end
end RationalCurves.Positivity
