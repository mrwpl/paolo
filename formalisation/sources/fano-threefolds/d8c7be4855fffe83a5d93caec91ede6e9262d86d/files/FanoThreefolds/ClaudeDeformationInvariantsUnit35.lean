import FanoThreefolds.PanelBRestartBoundCombined

/-!
# Unit 35: an invertible sheaf on a polarised integral threefold such that both it and an
inverse have nonzero global sections is trivial

This is the pointwise input for the closedness half of the kernel-constancy argument:
on a fibre `L_t` is trivial iff `h⁰(L_t) ≥ 1` and `h⁰(L_t⁻¹) ≥ 1`. The proof uses the actual
intersection form: the zero scheme `D` of a nonzero section is an effective Cartier divisor,
`D · A² > 0` unless `D = ∅`, and `(L + L⁻¹) · A² = 0`.
-/

open CategoryTheory AlgebraicGeometry Opposite
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelB.DegreeBound

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))

/-- A nonzero section either trivialises the class or the class has positive `A²`-degree. -/
theorem eq_zero_or_pos₃₅ [IsProper s] [IsIntegral X] (hd : topologicalKrullDim X = 3)
    {A L : X.Modules} [ha : Stacks.Ample.IsInvertibleModule X A]
    [hl : Stacks.Ample.IsInvertibleModule X L] (amp : Scheme.Modules.IsAmple X A)
    (v : Γ(L, ⊤)) (nv : v ≠ 0) :
    X.picardClass L hl = 0 ∨
      0 < picardIntersection k s (𝟙 X) 3 hd.le
        ![X.picardClass L hl, X.picardClass A ha, X.picardClass A ha] := by
  let t := Stacks.SheafOfModules.sectionsOfTop L v
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top L v
  have reg := isRegularSection_of_eval_top_ne_zero L t (ht.trans_ne nv)
  let D := zeroScheme X L (t.eval (op ⊤))
  letI hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).2 reg
  have represented : Stacks.Divisors.picardClass D = X.picardClass L hl :=
    (X.picardClass_eq_iff _ _ _ _).2
      ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg).symm⟩
  by_cases nonempty : (D.support : Set X).Nonempty
  · right
    have pos := fixedDivisor_ampleSquare_positive s hd A amp D nonempty
    rwa [represented] at pos
  · left
    have top : D = ⊤ := (Scheme.IdealSheafData.support_eq_bot_iff D).1
      (SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp nonempty))
    exact represented.symm.trans
      ((Stacks.Divisors.picardClass_congr top).trans Stacks.Divisors.picardClass_top)

/-- **Both `L` and an inverse `M` have nonzero sections ⇒ `L` is trivial**, on a proper integral
threefold carrying an ample invertible sheaf. -/
theorem picardClass_eq_zero_of_sections₃₅ [IsProper s] [IsIntegral X]
    (hd : topologicalKrullDim X = 3)
    {A L M : X.Modules} [ha : Stacks.Ample.IsInvertibleModule X A]
    [hl : Stacks.Ample.IsInvertibleModule X L] [hm : Stacks.Ample.IsInvertibleModule X M]
    (amp : Scheme.Modules.IsAmple X A)
    (inv : X.picardClass L hl + X.picardClass M hm = 0)
    (v : Γ(L, ⊤)) (nv : v ≠ 0) (w : Γ(M, ⊤)) (nw : w ≠ 0) :
    X.picardClass L hl = 0 := by
  let φ := (picardIntersection k s (𝟙 X) 3 hd.le).toLinearMap
    ![0, X.picardClass A ha, X.picardClass A ha] 0
  have hφ : ∀ z, φ z = picardIntersection k s (𝟙 X) 3 hd.le
      ![z, X.picardClass A ha, X.picardClass A ha] := by
    intro z
    change picardIntersection k s (𝟙 X) 3 hd.le
      (Function.update ![0, X.picardClass A ha, X.picardClass A ha] 0 z) = _
    congr 1
    funext j
    fin_cases j <;> simp
  have sum : φ (X.picardClass L hl) + φ (X.picardClass M hm) = 0 := by
    rw [← map_add, inv, map_zero]
  rw [hφ, hφ] at sum
  rcases eq_zero_or_pos₃₅ s hd amp v nv with h | h
  · exact h
  rcases eq_zero_or_pos₃₅ s hd amp w nw with h' | h'
  · rw [h', add_zero] at inv
    exact inv
  · omega

end FanoThreefolds.PanelF.Claude20261208
