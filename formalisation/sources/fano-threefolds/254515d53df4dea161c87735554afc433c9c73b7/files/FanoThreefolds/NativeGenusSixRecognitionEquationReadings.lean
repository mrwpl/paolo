import FanoThreefolds.NativeGenusSixRecognitionEntrySpan
import FanoThreefolds.PanelBLinearSubstitution

/-! Lift the eleven readings through the complete hyperplane system.
The sixth quadric is first formed on the seven-plane and then extended
to the cone ambient space using a linear splitting. -/

open Module MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (One variableForm variableBasis variableBasis_apply
  restrictForm substitution linearPart_surjective exists_splitting)
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

namespace Presentation

noncomputable def onForms {n : ℕ} (r : One k n →ₗ[k] R) : MvPolynomial (Fin (n+1)) k →ₐ[k] R :=
  aeval (fun i => r (variableForm k n i))

theorem onForms_val {n : ℕ} (r : One k n →ₗ[k] R) (x : One k n) :
    onForms r x.val = r x := by
  have h : (onForms r).toLinearMap.comp (One k n).subtype = r := by
    apply (variableBasis k n).ext
    intro i
    rw [variableBasis_apply]
    exact aeval_X _ i
  exact LinearMap.congr_fun h x

/-- Order the extra quadric first, followed by the five native cone quadrics. -/
noncomputable def six (b : Fin 11 → One k 7) (F : polyGrading k 10 2) :
    Fin 6 → polyGrading k 7 2 :=
  Fin.cons (restrictForm b F) (fun i => restrictForm b (GenusSix.coneQuadric k i))

theorem on_restriction (L : One k 7 →ₗ[k] R) (b : Fin 11 → One k 7)
    (F : polyGrading k 10 2) :
    onForms L (restrictForm b F).val = aeval (fun i => L (b i)) F.val := by
  change onForms L (aeval (fun i => (b i).val) F.val) = _
  rw [comp_aeval_apply]
  simp_rw [onForms_val]

theorem extend_quadric (b : Fin 11 → One k 7) (span : Submodule.span k (Set.range b) = ⊤)
    (q : polyGrading k 7 2) :
    ∃ F : polyGrading k 10 2, restrictForm b F = q := by
  obtain ⟨s,hs⟩ := exists_splitting (m := 10) (n := 7) b (linearPart_surjective b span)
  exact ⟨restrictForm s q,Subtype.ext (RingHom.congr_fun hs q.val)⟩

noncomputable def perturb (u : R →ₗ[k] k) : R →ₗ[k] R :=
  LinearMap.id + (Algebra.linearMap k R).comp u

theorem perturb_eq (u : R →ₗ[k] k) (v : R) :
    perturb u v = v + algebraMap k R (u v) := rfl

variable {V : Submodule k R} {ρ : R →ₐ[k] k}

theorem first_fixed {x : R} (hx : x ∈ orderSpace V ρ 1) : perturb ρ.toLinearMap x = x := by
  have h := hx.2
  change x ∈ RingHom.ker ρ ^ 1 at h
  rw [pow_one,RingHom.mem_ker] at h
  change x + algebraMap k R (ρ x) = x
  rw [h,map_zero,add_zero]

noncomputable def extra (w t : One k 7) (v : Fin 3 ⊕ Fin 4 → One k 7)
    (G : homogeneousSubmodule (Fin 3 ⊕ Fin 4) k 2) : polyGrading k 7 2 :=
  ⟨w.val * t.val - aeval (fun i => (v i).val) G.val,by
    have mem := evaluate_in (fun i => (v i).val) (homogeneousSubmodule (Fin 8) k 1)
      (fun i => (v i).property) (show G.val.IsHomogeneous 2 from G.property)
    rw [homogeneousSubmodule_one_pow] at mem
    exact (IsHomogeneous.mul w.property t.property).sub mem⟩

theorem extra_val (L : One k 7 →ₗ[k] R) (w t : One k 7)
    (v : Fin 3 ⊕ Fin 4 → One k 7) (G : homogeneousSubmodule (Fin 3 ⊕ Fin 4) k 2) :
    onForms L (extra w t v G).val =
      L w * L t - aeval (fun i => L (v i)) G.val := by
  change onForms L (w.val * t.val - aeval (fun i => (v i).val) G.val) = _
  rw [map_sub,map_mul,onForms_val,onForms_val,comp_aeval_apply]
  simp_rw [onForms_val]

end Presentation

namespace PluckerFrame
open Presentation

variable {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ} (P : PluckerFrame V f)
  {L : One k 7 →ₗ[k] R} {z : R} {b : Fin 11 → One k 7}

theorem read_cone (e : ∀ i, L (b i) = P.coordinates z i)
    (H : R →ₗ[k] R) (i : Fin 5) :
    onForms (H.comp L) (restrictForm b (GenusSix.coneQuadric k i)).val =
      PanelB.Plucker.five (H ∘ P.entries) i := by
  rw [on_restriction]
  change aeval (fun j => (H.comp L) (b j))
    (rename (Fin.succ : Fin 10 → Fin 11) (PanelB.pluckerQuadrics k i).val) = _
  rw [aeval_rename,PanelB.Plucker.aeval_quadric]
  have h : (fun j => (H.comp L) (b j)) ∘ (Fin.succ : Fin 10 → Fin 11) = H ∘ P.entries := by
    funext j
    simp only [Function.comp_apply,LinearMap.comp_apply,e,coordinates,Fin.cons_succ]
  rw [h]

theorem translated_pivot : perturb ρ.toLinearMap P.w = P.w + 1 := by
  change P.w + algebraMap k R (ρ P.w) = _
  rw [P.value,map_one]

variable [CharZero k] [IsAlgClosed k]

theorem lift_coordinates (inj : Function.Injective L) (range : V = LinearMap.range L) :
    ∃ (z : R) (b : Fin 11 → One k 7), z ∈ V ∧ Submodule.span k (Set.range b) = ⊤ ∧
      ∀ i, L (b i) = P.coordinates z i := by
  obtain ⟨z,hz,span⟩ := P.complete_coordinates
  have h (i : Fin 11) : ∃ t : One k 7, L t = P.coordinates z i :=
    (show P.coordinates z i ∈ LinearMap.range L from range.le (P.coordinates_mem hz i))
  choose b hb using h
  refine ⟨z,b,hz,?_,hb⟩
  have gen : (Submodule.span k (Set.range b)).map L = LinearMap.range L := by
    rw [Submodule.map_span,← Set.range_comp',
      show (fun i => L (b i)) = P.coordinates z from funext hb,span,range]
  refine top_unique fun x _ => ?_
  obtain ⟨y,hy,eq⟩ := gen.ge (show L x ∈ LinearMap.range L from ⟨x,rfl⟩)
  exact inj eq ▸ hy

/-- The extra equation vanishes in the given chart and reads as the
complementary double after translation by the value at the mark. -/
theorem lift_extra [IsDomain R] (range : V = LinearMap.range L)
    (span : Submodule.span k (Set.range b) = ⊤) :
    ∃ F : polyGrading k 10 2,
      onForms L (restrictForm b F).val = 0 ∧
      onForms ((perturb ρ.toLinearMap).comp L) (restrictForm b F).val = P.y 0 := by
  obtain ⟨G,eq⟩ := P.pivot_equation
  let v := Sum.elim P.x P.y
  have low (i) : v i ∈ orderSpace V ρ 1 := by
    cases i with
    | inl i => exact P.basis.parameters i
    | inr i => exact orderSpace_anti V ρ (by decide : 1 ≤ 2) (P.basis.doubles i)
  choose r hr using (show ∀ i, ∃ t : One k 7, L t = v i from fun i => range.le (low i).1)
  obtain ⟨w,hw⟩ := (show P.w ∈ LinearMap.range L from range.le P.pivot)
  obtain ⟨t,ht⟩ := (show P.y 0 ∈ LinearMap.range L from range.le (P.basis.doubles 0).1)
  obtain ⟨F,hF⟩ := extend_quadric b span (extra w t r G)
  have read : (fun i => L (r i)) = Sum.elim P.x P.y := funext hr
  have shifted : (fun i => ((perturb ρ.toLinearMap).comp L) (r i)) = Sum.elim P.x P.y := by
    funext i
    exact (congrArg (perturb ρ.toLinearMap) (hr i)).trans (first_fixed (low i))
  have fix := first_fixed (orderSpace_anti V ρ (by decide : 1 ≤ 2) (P.basis.doubles 0))
  refine ⟨F,?_,?_⟩
  · rw [hF,extra_val,hw,ht,read,eq,sub_self]
  · rw [hF,extra_val,shifted,LinearMap.comp_apply,LinearMap.comp_apply,hw,ht,
      P.translated_pivot,fix,add_mul,one_mul,← eq]
    abel

theorem all_vanish (e : ∀ i, L (b i) = P.coordinates z i)
    {F : polyGrading k 10 2} (extra_zero : onForms L (restrictForm b F).val = 0) :
    ∀ i, onForms L (six b F i).val = 0 := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [six,Fin.cons_zero] using extra_zero
  | succ i =>
    simp only [six,Fin.cons_succ,on_restriction]
    rw [show (fun j => L (b j)) = P.coordinates z from funext e]
    exact P.cone_equations z i

end PluckerFrame
end FanoThreefolds.PanelE.GenusSixRecognition
