import RationalCurves.OneSliceCost

/-! An excess over the total restriction cost gives an actual nonzero
section of a power of the difference minus one ample twist. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

open MiyaokaMori.CoherentDevissage
variable (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsNoetherian X]
variable [IsIntegral X] (hp : IsProjectiveOver K X)
  (T H A : X.Modules) [T.IsLineBundle] [H.IsLineBundle] [A.IsLineBundle]
  (ht : IsAmple T) (ha : IsAmple H) (ft : Free T) (fa : Free H)
  (e : Scheme.Modules.tensor T (dual H) ≅ A)

include hp ht ha ft fa e in
theorem gain (b : ℤ) (w : Tests K T H b) (d : ℕ) (hd : topologicalKrullDim X = d)
    (hb : (d : ℤ) < b) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Γ(difference A H n,⊤), t ≠ 0 := by
  obtain ⟨s,hs⟩ := fa.section
  obtain ⟨D,_,⟨u⟩⟩ := exists_effectiveCartierDivisor_of_regular_section H s
    (isRegular_germ_of_ne_zero H s hs)
  have h : Growth b d (sizes K T (𝟙_ X.Modules)) (cost K T H (𝟙_ X.Modules)) :=
    growth_on_integral K d X hp hd T H ht ha ft fa w
  rw [cost_on K hp T H ht D u] at h
  obtain ⟨N,hN⟩ := positive_tail
    (fun n => count K (Scheme.Modules.tensor (𝟙_ X.Modules) (tensorPow T n)))
    (fun n => count K (Scheme.Modules.tensor (cutModule D.idealSheaf) (tensorPow T n))) h hb
  let n := N + 1
  have hh := hN n (Nat.le_succ N)
  let u₁ : Scheme.Modules.tensor (𝟙_ X.Modules) (tensorPow T n) ≅ tensorPow T n := unitTensorLeftIso _
  rw [count_iso K u₁] at hh
  have hq := all_costs K hp H D u fa (tensorPow T n) (n+1)
  rw [Nat.cast_succ,count_iso K (final_fall H T n A e)] at hq
  have : (difference A H n).IsCoherent := by
    have := coherent_unit (X := X)
    have := coherent_twist (difference A H n) (𝟙_ X.Modules)
    let e₀ : Scheme.Modules.tensor (𝟙_ X.Modules) (difference A H n) ≅ difference A H n := unitTensorLeftIso _
    exact isCoherent_of_iso e₀
  refine ⟨n,Nat.succ_pos _,(count_pos K hp _).mp ?_⟩
  omega

end
end RationalCurves.Positivity
