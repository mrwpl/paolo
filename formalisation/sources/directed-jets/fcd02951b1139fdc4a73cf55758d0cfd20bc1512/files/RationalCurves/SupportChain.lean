import RationalCurves.LeadingPoints

/-! A finite dimensional nonempty closed set has a point realizing its
dimension. A chain of irreducible closed sets gives the point explicitly. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open TopologicalSpace Topology MiyaokaMori.CoherentDevissage
open scoped AlgebraicGeometry

variable {X : Scheme.{u}} {T : Set X} {d : ℕ}

theorem dimension_point (hT : IsClosed T) (hd : topologicalKrullDim T = d) :
    ∃ x ∈ T, topologicalKrullDim (closure {x} : Set X) = d := by
  obtain ⟨l,hl⟩ := Order.le_krullDim_iff.mp hd.ge
  let f : IrreducibleCloseds T → IrreducibleCloseds X :=
    IrreducibleCloseds.map Subtype.val continuous_subtype_val
  have hf : StrictMono f := IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
  let e : IrreducibleCloseds X ≃o X := @irreducibleSetEquivPoints X _ _ _
  let x := e (f l.last)
  have hx : x ∈ T := by
    have him : (f l.last : Set X) ⊆ T := by
      show closure (Subtype.val '' (l.last : Set T)) ⊆ T
      exact hT.closure_subset_iff.mpr (by rintro _ ⟨z,_,rfl⟩; exact z.2)
    have h : x ∈ closure (f l.last : Set X) := (f l.last).2.isGenericPoint_genericPoint_closure.mem
    exact him ((f l.last).3.closure_subset_iff.mpr (Set.Subset.refl _) h)
  refine ⟨x,hx,le_antisymm ((topologicalKrullDim_mono
    (hT.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx))).trans hd.le) ?_⟩
  have hle : (d : ℕ∞) ≤ Order.height x := by
    rw [← hl]
    exact (Order.length_le_height_last (p := l)).trans
      (Order.height_le_height_apply_of_strictMono (e ∘ f) (e.strictMono.comp hf) l.last)
  rw [← Intersection.pointClosureDimension_eq_topologicalKrullDim_closure]
  exact WithBot.coe_le_coe.mpr hle

theorem finite_support_dim (hT : T.Nonempty)
    (hd : topologicalKrullDim T ≤ (d : WithBot ℕ∞)) :
    ∃ e : ℕ, e ≤ d ∧ topologicalKrullDim T = e := by
  have hn : 0 ≤ topologicalKrullDim T := by
    obtain ⟨x,hx⟩ := hT
    have : Nonempty (IrreducibleCloseds T) :=
      ⟨⟨closure {(⟨x,hx⟩ : T)},isIrreducible_singleton.closure,isClosed_closure⟩⟩
    exact Order.krullDim_nonneg
  generalize topologicalKrullDim T = z at hn hd ⊢
  cases z with
  | bot => simp at hn
  | coe z =>
    have h : z ≤ (d : ℕ∞) := by exact_mod_cast hd
    have ht := ne_top_of_le_ne_top (ENat.natCast_ne_top d) h
    exact ⟨z.toNat,by exact_mod_cast (ENat.coe_toNat ht).le.trans h,by
      change (z : WithBot ℕ∞) = ((z.toNat : ℕ∞) : WithBot ℕ∞)
      rw [ENat.coe_toNat ht]⟩

end
end RationalCurves.Positivity
