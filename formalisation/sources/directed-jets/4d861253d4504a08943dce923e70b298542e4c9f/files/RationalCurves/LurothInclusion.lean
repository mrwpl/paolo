import Mathlib.FieldTheory.RatFunc.Luroth

/-! Lüroth with the original field of constants. This does not use
a perfectness or separability hypothesis. -/

namespace RationalCurves.Extension
noncomputable section
variable {K L : Type*} [Field K] [Field L]

theorem luroth (k : K →+* L) (f : L →+* RatFunc K)
    (hk : ∀ a : K, f (k a) = algebraMap K (RatFunc K) a)
    (hn : ∃ y : L, ∀ a : K, f y ≠ algebraMap K (RatFunc K) a) :
    ∃ e : L ≃+* RatFunc K, ∀ a, e (k a) = algebraMap K (RatFunc K) a := by
  letI : Algebra K L := k.toAlgebra
  let g : L →ₐ[K] RatFunc K := { f with commutes' := hk }
  have ht : g.fieldRange ≠ ⊥ := by
    obtain ⟨y,hy⟩ := hn
    have hm : g y ∈ g.fieldRange := ⟨y,rfl⟩
    intro e
    rw [e] at hm
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hm
    exact hy a ha.symm
  let e := g.equivFieldRange.trans (RatFunc.Luroth.algEquiv ht).symm
  exact ⟨e.toRingEquiv,e.commutes⟩

end
end RationalCurves.Extension
