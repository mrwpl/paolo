import RationalCurves.JetAlgebra.ZeroDimensionalEuler
import RationalCurves.JetAlgebra.ProperPolynomialExtension
import MiyaokaMori.AlgebraicGeometry.Chow.Snapper.Stacks0ben

/-! Explicit torsion-by-length convention. Rank-zero coherent factors have
zero-dimensional actual support. Stacks 0BEN with no twists and d=0 gives
their Euler characteristic as the sum of their actual local lengths. Over
the original algebraically closed field the point factors are one. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

attribute [-instance] Subtype.preorder in
theorem torsionSupport_dimension_zero (F : C.toScheme.Modules) [F.IsCoherent]
    (hF : coherentRank F = 0) (hs : F.support.Nonempty) :
    topologicalKrullDim F.support = 0 := by
  have hclosed := isClosed_support_of_isCoherent F
  letI : QuasiSober F.support := hclosed.isClosedEmbedding_subtypeVal.quasiSober
  let o : PartialOrder F.support := specializationOrder F.support
  letI : PartialOrder F.support := o
  have hmin : ∀ z : F.support, @IsMin F.support o.toLE z := by
    intro z w hwz
    have hη := generic_notMem_support_of_rank_zero C F hF
    have hzη : (z : C.toScheme) ≠ genericPoint C.toScheme := by
      intro he
      exact hη (he ▸ z.property)
    have hzclosed := curve_closed_off_generic C.dim_one hzη
    have hsp : z ⤳ w := hwz
    have he : (w : C.toScheme) = z := (hsp.map continuous_subtype_val).mem_closed hzclosed rfl
    exact le_of_eq (Subtype.ext he).symm
  have hk : @Order.krullDim F.support o.toPreorder = topologicalKrullDim F.support :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := F.support))).symm
  rw [← hk]
  letI : Nonempty F.support := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  exact le_antisymm ((@Order.krullDim_nonpos_iff_forall_isMin F.support o.toPreorder).mpr hmin)
    (@Order.krullDim_nonneg F.support o.toPreorder inferInstance)

def pointClosureEuler (ξ : C.toScheme) : ℤ :=
  letI : (C.toScheme.pointClosure ξ).Over (Spec (CommRingCat.of K)) :=
    ⟨C.toScheme.pointClosureι ξ ≫ (C.toScheme ↘ Spec (CommRingCat.of K))⟩
  sheafEulerCharacteristic (k := K) (C.toScheme.pointClosure ξ)
    (SheafOfModules.unit (C.toScheme.pointClosure ξ).ringCatSheaf)

theorem pointClosureEuler_eq_one [IsAlgClosed K] (ξ : C.toScheme)
    (hξ : topologicalKrullDim (closure {ξ} : Set C.toScheme) = 0) :
    pointClosureEuler C ξ = 1 := by
  letI : (C.toScheme.pointClosure ξ).Over (Spec (CommRingCat.of K)) :=
    ⟨C.toScheme.pointClosureι ξ ≫ (C.toScheme ↘ Spec (CommRingCat.of K))⟩
  apply zeroDimensionalIntegral_euler_one (C.toScheme.pointClosure ξ)
    (isProperOver_of_closedImmersion C.isProper (C.toScheme.pointClosureι ξ))
  exact hξ.le

theorem coherentDegree_torsion_lengths [IsAlgClosed K] (F : C.toScheme.Modules) [F.IsCoherent]
    (hF : coherentRank F = 0) (hs : F.support.Nonempty) :
    (coherentDegree C F : ℚ) =
      ∑ᶠ (ξ : C.toScheme) (_ : topologicalKrullDim (closure {ξ} : Set C.toScheme) = 0),
        ((Module.length (C.toScheme.presheaf.stalk ξ) (F.stalk ξ)).toNat : ℚ) := by
  let L : Fin 0 → C.toScheme.Modules := Fin.elim0
  letI : ∀ i, (L i).IsLineBundle := fun i => Fin.elim0 i
  obtain ⟨P,hP,hPn⟩ := exists_snapper_sub_components_totalDegree_lt C.toScheme C.isProper
    F L 0 (torsionSupport_dimension_zero C F hF hs)
  have hp : P = 0 := hP.resolve_right (by omega)
  have hh := hPn (fun i => Fin.elim0 i)
  have hsum :
      (∑ᶠ (ξ : C.toScheme) (_ : topologicalKrullDim (closure {ξ} : Set C.toScheme) = 0),
        ((Module.length (C.toScheme.presheaf.stalk ξ) (F.stalk ξ)).toNat : ℚ) *
          (pointClosureEuler C ξ : ℚ)) =
      ∑ᶠ (ξ : C.toScheme) (_ : topologicalKrullDim (closure {ξ} : Set C.toScheme) = 0),
        ((Module.length (C.toScheme.presheaf.stalk ξ) (F.stalk ξ)).toNat : ℚ) := by
    apply finsum_congr
    intro ξ
    apply finsum_congr
    intro hξ
    rw [pointClosureEuler_eq_one C ξ hξ]
    simp
  rw [coherentDegree_rank_zero C F hF]
  apply sub_eq_zero.mp
  change (sheafEulerCharacteristic (k := K) C.toScheme F : ℚ) - _ = 0
  rw [← hsum]
  simpa only [List.finRange_zero,List.foldl_nil,hp,map_zero,Nat.cast_zero,pointClosureEuler] using hh

theorem torsion_stalk_length_finite (F : C.toScheme.Modules) [F.IsCoherent]
    (hF : coherentRank F = 0) (ξ : C.toScheme) :
    Module.length (C.toScheme.presheaf.stalk ξ) (F.stalk ξ) ≠ ⊤ := by
  apply length_stalk_ne_top_of_forall_specializes F ξ
  intro η hsp hη
  have hηgeneric : η ≠ genericPoint C.toScheme := by
    intro he
    exact generic_notMem_support_of_rank_zero C F hF (he ▸ hη)
  exact (hsp.mem_closed (curve_closed_off_generic C.dim_one hηgeneric) rfl).symm

theorem coherentDegree_all_torsion_lengths [IsAlgClosed K] (F : C.toScheme.Modules) [F.IsCoherent]
    (hF : coherentRank F = 0) :
    (coherentDegree C F : ℚ) =
      ∑ᶠ (ξ : C.toScheme) (_ : topologicalKrullDim (closure {ξ} : Set C.toScheme) = 0),
        ((Module.length (C.toScheme.presheaf.stalk ξ) (F.stalk ξ)).toNat : ℚ) := by
  by_cases hs : F.support.Nonempty
  · exact coherentDegree_torsion_lengths C F hF hs
  have hempty : F.support = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
  rw [coherentDegree_zero_of_isZero C F (MiyaokaMori.CoherentDevissage.isZero_of_support_eq_empty F hempty),Int.cast_zero]
  symm
  apply finsum_eq_zero_of_forall_eq_zero
  intro ξ
  have hn : ξ ∉ F.support := by rw [hempty]; exact Set.notMem_empty ξ
  haveI : Subsingleton (F.stalk ξ) := not_nontrivial_iff_subsingleton.mp hn
  rw [Module.length_eq_zero_iff.mpr inferInstance]
  simp

end
end RationalCurves.JetAlgebra
