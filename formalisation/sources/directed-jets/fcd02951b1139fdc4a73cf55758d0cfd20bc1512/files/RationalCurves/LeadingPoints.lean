import RationalCurves.IntegralSupport
import MiyaokaMori.AlgebraicGeometry.Varieties.Points.PointClosureSubscheme
import MiyaokaMori.AlgebraicGeometry.Chow.Cycles.AlgebraicCycles
import Mathlib.Topology.KrullDimension

/-! Finitely many points of largest dimension. Adapted from
AlgebraicGeometry/Chow/Snapper/SnapperLowDegreeInvariant.lean,
MiyaokaMori 19bb10861c147ef393d002cdb03489130b653880, frenzymath,
Apache-2.0. We use just the dimension arguments for section counts. -/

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

theorem topologicalKrullDim_mono {Y : Type*} [TopologicalSpace Y] {S S' : Set Y} (h : S ⊆ S') :
    topologicalKrullDim S ≤ topologicalKrullDim S' := by
  let g : S → S' := fun s => ⟨s.1, h s.2⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have hcomp : IsInducing ((Subtype.val : S' → Y) ∘ g) := by
    have : (Subtype.val : S' → Y) ∘ g = (Subtype.val : S → Y) := funext fun _ => rfl
    rw [this]
    exact IsInducing.subtypeVal
  exact (IsInducing.of_comp hg continuous_subtype_val hcomp).topologicalKrullDim_le

/-- A point `ξ` with `dim closure{ξ} = d` inside a closed set `T` of dimension `≤ d` has no proper
generalization in `T` (Stacks 0BEN, proof, first paragraph: "`ξ` is a generic point of an irreducible
component of `Supp F`"). -/
theorem eq_of_specializes_of_dim_closure_eq {X : AlgebraicGeometry.Scheme.{u}} {T : Set X}
    (hT : IsClosed T) {d : ℕ} (hTd : topologicalKrullDim T ≤ (d : WithBot ℕ∞)) {ξ η : X}
    (hξ : topologicalKrullDim (closure {ξ} : Set X) = (d : WithBot ℕ∞)) (hη : η ∈ T)
    (hηξ : η ⤳ ξ) : η = ξ := by
  by_contra hne
  have hle : ξ ≤ η := hηξ
  have hlt : ξ < η := lt_of_le_not_ge hle fun h => hne (hηξ.antisymm h).eq
  have h1 : Order.height ξ + 1 ≤ Order.height η := Order.height_add_one_le hlt
  have hξh : ((Order.height ξ : ℕ∞) : WithBot ℕ∞) = (d : WithBot ℕ∞) :=
    (AlgebraicGeometry.Intersection.pointClosureDimension_eq_topologicalKrullDim_closure X ξ).trans hξ
  have hξd : Order.height ξ = (d : ℕ∞) := by exact_mod_cast hξh
  have hηsub : (closure {η} : Set X) ⊆ T :=
    hT.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη)
  have hηh : ((Order.height η : ℕ∞) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
    rw [show ((Order.height η : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim (closure {η} : Set X) from
      AlgebraicGeometry.Intersection.pointClosureDimension_eq_topologicalKrullDim_closure X η]
    exact le_trans (topologicalKrullDim_mono hηsub) hTd
  have hηd : Order.height η ≤ (d : ℕ∞) := by exact_mod_cast hηh
  rw [hξd] at h1
  have h2 : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by
    push_cast
    exact h1.trans hηd
  have h3 : d + 1 ≤ d := by exact_mod_cast h2
  omega

/-- Two points whose closures have the same finite dimension `d`, one specializing to the other, are
equal. -/
theorem eq_of_mem_closure_of_dim_closure_eq {X : AlgebraicGeometry.Scheme.{u}} {d : ℕ} {ξ η : X}
    (hξ : topologicalKrullDim (closure {ξ} : Set X) = (d : WithBot ℕ∞))
    (hη : topologicalKrullDim (closure {η} : Set X) = (d : WithBot ℕ∞))
    (hmem : η ∈ closure ({ξ} : Set X)) : η = ξ := by
  have hξη : ξ ⤳ η := specializes_iff_mem_closure.mpr hmem
  exact (eq_of_specializes_of_dim_closure_eq isClosed_closure hξ.le hη (subset_closure rfl) hξη).symm

/-- In a Noetherian scheme, the points `ξ` of a closed set `T` with `dim T ≤ d` and
`dim closure{ξ} = d` are finitely many (generic points of irreducible components of `T`). -/
theorem finite_setOf_dim_closure_eq {X : AlgebraicGeometry.Scheme.{u}} [NoetherianSpace X]
    {T : Set X} (hT : IsClosed T) {d : ℕ} (hTd : topologicalKrullDim T ≤ (d : WithBot ℕ∞)) :
    {ξ : X | ξ ∈ T ∧ topologicalKrullDim (closure {ξ} : Set X) = (d : WithBot ℕ∞)}.Finite := by
  classical
  have hqs : QuasiSober T := hT.isClosedEmbedding_subtypeVal.quasiSober
  have hfin : (genericPoints T).Finite :=
    genericPoints.finite (NoetherianSpace.finite_irreducibleComponents (α := T))
  refine (hfin.image Subtype.val).subset ?_
  rintro ξ ⟨hξT, hξd⟩
  refine ⟨⟨ξ, hξT⟩, ?_, rfl⟩
  -- `closure {⟨ξ, _⟩}` is an irreducible component of `T`
  show closure ({⟨ξ, hξT⟩} : Set T) ∈ irreducibleComponents T
  refine ⟨isIrreducible_singleton.closure, fun t ht hsub => ?_⟩
  -- `t ⊆ closure t = closure {γ}` for the generic point `γ` of `closure t`; `γ ⤳ ξ`, so `γ = ξ`
  have hγ : IsGenericPoint ht.genericPoint (closure t) := ht.isGenericPoint_genericPoint_closure
  have hξt : (⟨ξ, hξT⟩ : T) ∈ closure t := subset_closure (hsub (subset_closure rfl))
  have hγξ : ht.genericPoint ⤳ (⟨ξ, hξT⟩ : T) := hγ.specializes hξt
  have hγξ' : (ht.genericPoint : X) ⤳ ξ := hγξ.map continuous_subtype_val
  have heq : (ht.genericPoint : X) = ξ :=
    eq_of_specializes_of_dim_closure_eq hT hTd hξd ht.genericPoint.2 hγξ'
  have heq' : ht.genericPoint = (⟨ξ, hξT⟩ : T) := Subtype.ext heq
  calc t ⊆ closure t := subset_closure
    _ = closure {ht.genericPoint} := hγ.def.symm
    _ = closure {(⟨ξ, hξT⟩ : T)} := by rw [heq']

end
end RationalCurves.Positivity
