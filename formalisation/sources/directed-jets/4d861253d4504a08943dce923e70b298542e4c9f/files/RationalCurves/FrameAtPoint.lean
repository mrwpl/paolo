import RationalCurves.PointRestriction

/-! Lift a local frame on the reduced closed point. No rational
point or smoothness hypotheses on the ambient scheme are needed. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open SectionRestrictionSequenceAux MiyaokaMori.CoherentDevissage
variable {X : Scheme.{u}}

theorem global_frame [Subsingleton X] (M : X.Modules) [M.IsLineBundle] (z : X) :
    ∃ t : Γ(M,⊤), z ∈ M.nonvanishingLocus t := by
  obtain ⟨U,hz,t,ht⟩ := exists_frame M z
  have e : U = ⊤ := top_unique (fun x _ => (Subsingleton.elim z x) ▸ hz)
  subst U
  exact ⟨t,ht.germ_notMem_maximalIdeal_smul hz⟩

abbrev pointIdeal (y : X) : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
  (⟨closure {y},isClosed_closure⟩ : TopologicalSpace.Closeds X)

theorem coherent_pointIdeal [IsNoetherian X] (y : X) : (pointIdeal y).toModules.IsCoherent := by
  let I := pointIdeal y
  have hq := unit_isQuasicoherent X
  have : (𝟙_ X.Modules).IsCoherent := by
    rw [← unit_eq_tensorUnit X] at hq ⊢
    exact ⟨hq,inferInstance⟩
  have : ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules)).IsCoherent :=
    pointClosureUnitPushforward_isCoherent y
  exact isCoherent_kernel (unitHom I)

theorem point_subsingleton (y : X) (hc : IsClosed {y}) : Subsingleton (X.pointClosure y) := by
  have he : ∀ z, X.pointClosureι y z = y := by
    intro z
    have h : X.pointClosureι y z ∈ Set.range (X.pointClosureι y) := ⟨z,rfl⟩
    rw [range_closure,hc.closure_eq] at h
    exact h
  exact ⟨fun a b => (X.pointClosureι y).isClosedEmbedding.injective ((he a).trans (he b).symm)⟩

theorem lift_point (y : X) (hc : IsClosed {y}) (M : X.Modules) [M.IsLineBundle]
    (h : Acyclic (Scheme.Modules.tensor (pointIdeal y).toModules M)) :
    ∃ t : Γ(M,⊤), y ∈ M.nonvanishingLocus t := by
  have := point_subsingleton y hc
  let z := genericPoint (X.pointClosure y)
  let i := X.pointClosureι y
  obtain ⟨t,ht⟩ := global_frame ((Scheme.Modules.pullback i).obj M) z
  obtain ⟨s,hs⟩ := lift_restriction (pointIdeal y) M h t
  have he : sectionPullbackAlong i s = t := hs
  rw [← he,mem_nonvanishingLocus_sectionPullbackAlong] at ht
  exact ⟨s,(show i z = y from Scheme.pointClosureι_genericPoint y) ▸ ht⟩

end
end RationalCurves.Positivity
