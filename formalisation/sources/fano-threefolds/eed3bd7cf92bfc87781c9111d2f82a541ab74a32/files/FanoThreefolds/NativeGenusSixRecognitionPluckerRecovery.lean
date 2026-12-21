import FanoThreefolds.NativeGenusSixRecognitionCorrectedRows
import FanoThreefolds.NativeGenusSixRecognitionGeometricMark
import FanoThreefolds.NativeGenusSixConstructionConeForms
import FanoThreefolds.PanelBPluckerChartIdeal

/-! The normalized affine readings give ten Plücker entries ordered as
01, 02, 03, 04, 12, 13, 14, 23, 24, 34. Their five relations are the
values of the actual cone quadrics with the vertex coordinate prepended. -/

open Module MvPolynomial
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PluckerFrame

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ} (P : PluckerFrame V f)

def entries : Fin 10 → R :=
  ![P.w,P.U 0,P.U 1,P.U 2,P.T 0,P.T 1,P.T 2,P.y 3,-P.y 2,P.y 1]

def coordinates (z : R) : Fin 11 → R := Fin.cons z P.entries

theorem entries_mem (i : Fin 10) : P.entries i ∈ V := by
  fin_cases i
  · exact P.pivot
  · exact (P.left.mem 0).1
  · exact (P.left.mem 1).1
  · exact (P.left.mem 2).1
  · exact (P.right.mem 0).1
  · exact (P.right.mem 1).1
  · exact (P.right.mem 2).1
  · exact (P.basis.doubles 3).1
  · exact V.neg_mem (P.basis.doubles 2).1
  · exact (P.basis.doubles 1).1

theorem coordinates_mem {z : R} (hz : z ∈ V) (i : Fin 11) : P.coordinates z i ∈ V := by
  cases i using Fin.cases with
  | zero => simpa only [coordinates,Fin.cons_zero] using hz
  | succ i => simpa only [coordinates,Fin.cons_succ] using P.entries_mem i

set_option maxHeartbeats 450000 in
theorem five (i : Fin 5) : PanelB.Plucker.five P.entries i = 0 := by
  have e0 : P.U 1 * P.T 2 - P.U 2 * P.T 1 = P.w * P.y 1 := P.minors 0
  have e1 : P.U 2 * P.T 0 - P.U 0 * P.T 2 = P.w * P.y 2 := P.minors 1
  have e2 : P.U 0 * P.T 1 - P.U 1 * P.T 0 = P.w * P.y 3 := P.minors 2
  have a : ∑ i : Fin 3, P.U i * P.y i.succ = 0 := P.left.relation.trans (zero_smul _ _)
  have b : ∑ i : Fin 3, P.T i * P.y i.succ = 0 := P.right.relation.trans (zero_smul _ _)
  rw [Fin.sum_univ_three] at a b
  fin_cases i
  · change P.w * P.y 3 - P.U 0 * P.T 1 + P.U 1 * P.T 0 = 0
    linear_combination -e2
  · change P.w * (-P.y 2) - P.U 0 * P.T 2 + P.U 2 * P.T 0 = 0
    linear_combination e1
  · change P.w * P.y 1 - P.U 1 * P.T 2 + P.U 2 * P.T 1 = 0
    linear_combination -e0
  · change P.U 0 * P.y 1 - P.U 1 * (-P.y 2) + P.U 2 * P.y 3 = 0
    rw [mul_neg,sub_neg_eq_add]
    exact a
  · change P.T 0 * P.y 1 - P.T 1 * (-P.y 2) + P.T 2 * P.y 3 = 0
    rw [mul_neg,sub_neg_eq_add]
    exact b

/-- All five cone equations hold for every choice of vertex coordinate. -/
theorem cone_equations (z : R) (i : Fin 5) :
    aeval (P.coordinates z) (GenusSix.coneQuadric k i).val = 0 := by
  change aeval (Fin.cons z P.entries : Fin 11 → R)
    (rename (Fin.succ : Fin 10 → Fin 11) (PanelB.pluckerQuadrics k i).val) = 0
  rw [aeval_rename,Fin.cons_comp_succ,PanelB.Plucker.aeval_quadric]
  exact P.five i

theorem pivot_span : Submodule.span k {P.w} ⊔ orderSpace V ρ 1 = V := by
  refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem P.w V).mpr P.pivot)
    (orderSpace_le V ρ 1)) ?_
  intro r hr
  have h : r - ρ r • P.w ∈ orderSpace V ρ 1 := by
    refine ⟨V.sub_mem hr (V.smul_mem _ P.pivot),?_⟩
    rw [pow_one]
    change ρ (r - ρ r • P.w) = 0
    rw [map_sub,map_smul,P.value,smul_eq_mul,mul_one,sub_self]
  exact Submodule.mem_sup.mpr ⟨ρ r • P.w,Submodule.mem_span_singleton.mpr ⟨ρ r,rfl⟩,
    _,h,by abel⟩

/-- The extra equation also uses the normalized recovered pivot. -/
theorem pivot_equation [CharZero k] [IsAlgClosed k] [IsDomain R] :
    ∃ Q : homogeneousSubmodule (Fin 3 ⊕ Fin 4) k 2,
      P.w * P.y 0 = aeval (Sum.elim P.x P.y) Q.val := by
  have h : P.w * P.y 0 ∈ orderSpace (V*V) ρ 2 :=
    ⟨Submodule.mul_mem_mul P.pivot (P.basis.doubles 0).1,
      Ideal.mul_mem_left _ _ (P.basis.doubles 0).2⟩
  rw [← P.basis.first_square,← pow_two,← P.basis.nonpivot_span,← eval_power] at h
  obtain ⟨Q,hQ,valQ⟩ := h
  exact ⟨⟨Q,hQ⟩,valQ.symm⟩

end PluckerFrame

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open GenusBound GenusBound.GenericLine LowGenus
open PanelB.LinearSection (One)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The intrinsic genus-six hypotheses supply the five native cone
identities at a rational mark in every standard affine chart. -/
theorem intrinsic_plucker_chart (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule Y A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple Y A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : Y.picardGroup, Y.picardClass A a = n • B} 1 →
    anticanonicalGenus s = 6 →
    ∃ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 7),
      IsClosedImmersion j ∧ CompletePolarization s j ∧
      ∀ a : Fin 8,
        letI := chartAlgebra j a
        ∃ (L : One k 7 →ₗ[k] chart j a) (ρ : chart j a →ₐ[k] k) (f : Frame ρ)
          (P : PluckerFrame (LinearMap.range L) f),
          Function.Injective L ∧ (∀ x, L x = normalized j a x.val) ∧
          ∀ z : chart j a, ∀ i, aeval (P.coordinates z) (GenusSix.coneQuadric k i).val = 0 := by
  refine fun ample rho index genus => ?_
  obtain ⟨j,cl,comp,marks⟩ := intrinsic_marked_chart s dim ample rho index genus
  letI := cl
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  refine ⟨j,cl,comp,fun a => ?_⟩
  letI : Nonempty (subschemeChart j a) := ⟨⟨genericPoint Y,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  obtain ⟨L,ρ,f,inj,acts,o,free⟩ := marks a
  obtain ⟨P⟩ := o.plucker_frame f free
  exact ⟨L,ρ,f,P,inj,acts,P.cone_equations⟩

end FanoThreefolds.PanelE.GenusSixRecognition
