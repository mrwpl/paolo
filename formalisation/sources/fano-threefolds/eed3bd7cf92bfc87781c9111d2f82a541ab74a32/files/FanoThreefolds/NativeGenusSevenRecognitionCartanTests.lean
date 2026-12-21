import FanoThreefolds.NativeGenusSevenRecognitionPfaffians
import FanoThreefolds.NativeGenusSevenConstructionModel
import FanoThreefolds.PanelBLinearSubstitution

/-! A linear reading of the nine-dimensional space tests all ten
restrictions. Translation by the value isolates the Pfaffians, then
translation by the two first-jet directions isolates the five rows. -/

open Module MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (One variableForm variableBasis variableBasis_apply
  substitution substitution_X restrictForm)
universe u v

namespace FanoThreefolds.PanelE.GenusSevenRecognition

open Alternating
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n : ℕ} {A : Type v} [CommRing A] [Algebra k A]

noncomputable def onForms (r : One k n →ₗ[k] A) : MvPolynomial (Fin (n+1)) k →ₐ[k] A :=
  aeval (fun i => r (variableForm k n i))

theorem onForms_val (r : One k n →ₗ[k] A) (x : One k n) :
    onForms r x.val = r x := by
  have h : (onForms r).toLinearMap.comp (One k n).subtype = r := by
    apply (variableBasis k n).ext
    intro i
    rw [variableBasis_apply]
    exact aeval_X _ i
  exact LinearMap.congr_fun h x


noncomputable def cutQuadrics (p : Fin 16 → One k 8) : Fin 10 → polyGrading k 8 2 :=
  fun i => restrictForm p (GenusSeven.cartanQuadrics k i)

namespace Cartan

def left : Fin 5 → Fin 10 := ![0,1,2,3,4]
def right : Fin 5 → Fin 10 := ![5,6,7,8,9]

theorem sum_split (g : Fin 10 → A) :
    ∑ i, g i = (∑ i, g (left i)) + ∑ i, g (right i) := by
  have l : left = Fin.castAdd 5 := by funext i; fin_cases i <;> rfl
  have r : right = Fin.natAdd 5 := by funext i; fin_cases i <;> rfl
  rw [l,r]
  exact Fin.sum_univ_add (a := 5) (b := 5) g

private theorem read_first (φ : MvPolynomial (Fin 16) k →ₐ[k] A)
    {w : A} {x : Fin 10 → A} {z : Fin 5 → A}
    (e : ∀ i, φ (X i) = pack w x z i) (i : Fin 5) :
    φ (GenusSeven.cartanQuadrics k (left i)).val = w*z i - pf x i := by
  fin_cases i <;>
    simp [left,GenusSeven.cartanQuadrics,GenusSeven.quadraticMonomial,e,pack,pf] <;> ring

private theorem read_last (φ : MvPolynomial (Fin 16) k →ₐ[k] A)
    {w : A} {x : Fin 10 → A} {z : Fin 5 → A}
    (e : ∀ i, φ (X i) = pack w x z i) (i : Fin 5) :
    φ (GenusSeven.cartanQuadrics k (right i)).val = row x z i := by
  rw [row,sum_five]
  fin_cases i <;>
    simp [right,GenusSeven.cartanQuadrics,GenusSeven.quadraticMonomial,e,pack,matrix] <;> ring

theorem read_cut (p : Fin 16 → One k 8)
    (φ : MvPolynomial (Fin 9) k →ₐ[k] A)
    {w : A} {x : Fin 10 → A} {z : Fin 5 → A}
    (e : ∀ i, φ (p i).val = pack w x z i) :
    (∀ i, φ (cutQuadrics p (left i)).val = w*z i - pf x i) ∧
    ∀ i, φ (cutQuadrics p (right i)).val = row x z i := by
  let ψ : MvPolynomial (Fin 16) k →ₐ[k] A := φ.comp (aeval fun i => (p i).val)
  have h (i) : ψ (X i) = pack w x z i := by
    change φ (aeval (fun j => (p j).val) (X i)) = _
    rw [aeval_X,e]
  exact ⟨read_first ψ h,read_last ψ h⟩

theorem both (P : Fin 10 → Prop) (hl : ∀ i, P (left i)) (hr : ∀ i, P (right i)) :
    ∀ j, P j := by
  intro j
  fin_cases j
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hl 3
  · exact hl 4
  · exact hr 0
  · exact hr 1
  · exact hr 2
  · exact hr 3
  · exact hr 4

theorem column_elimination {z : Fin 5 → A} (ind : LinearIndependent k z)
    (d : Fin 5 → k) (m : Fin 5 → Fin 5 → k)
    (eq : ∑ i, d i • ∑ j, m i j • z j = 0) :
    ∀ j, ∑ i, d i * m i j = 0 := by
  have rel : (∑ j, (∑ i, d i * m i j) • z j) = 0 := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simpa only [Finset.smul_sum,smul_smul] using eq
  exact Fintype.linearIndependent_iff.mp ind _ rel

end Cartan

namespace SpinData

open Cartan

variable [CharZero k] [IsAlgClosed k] [IsDomain A]
    {ρ : A →ₐ[k] k} {V : Submodule k A} {f : Frame ρ} (S : SpinData V f)

theorem vanish (p : Fin 16 → One k 8) (φ : MvPolynomial (Fin 9) k →ₐ[k] A)
    (e : ∀ i, φ (p i).val = S.coords i) :
    ∀ i, φ (cutQuadrics p i).val = 0 := by
  obtain ⟨l,r⟩ := read_cut p φ (w := S.w) (x := S.x) (z := S.z) e
  exact both (fun i => φ (cutQuadrics p i).val = 0) (fun i => (l i).trans (sub_eq_zero.mpr (S.minors i).symm))
    (fun i => (r i).trans (S.kernel i))

private theorem read_sum (p : Fin 16 → One k 8)
    (L : One k 8 →ₗ[k] A) (e : ∀ i, L (p i) = S.coords i)
    (c : Fin 10 → k) (eq : ∑ i, c i • cutQuadrics p i = 0)
    (H : A →ₗ[k] A) :
    (∑ i, c (left i) • (H S.w * H (S.z i) - pf (H ∘ S.x) i)) +
    (∑ i, c (right i) • row (H ∘ S.x) (H ∘ S.z) i) = 0 := by
  let φ := onForms (H.comp L)
  have read (i) : φ (p i).val = pack (H S.w) (H ∘ S.x) (H ∘ S.z) i := by
    rw [show φ (p i).val = H (L (p i)) from onForms_val _ _,e]
    fin_cases i <;> rfl
  obtain ⟨l,r⟩ := read_cut p φ read
  have v : ∑ i, c i • φ (cutQuadrics p i).val = 0 := by
    have h := congrArg (fun g : polyGrading k 8 2 => φ g.val) eq
    simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,map_zero,map_sum,
      map_smul] using h
  rw [sum_split] at v
  simpa only [l,r,Function.comp_apply] using v

private noncomputable def perturb (u : A →ₗ[k] k) : A →ₗ[k] A :=
  LinearMap.id + (Algebra.linearMap k A).comp u

private theorem perturb_eq (u : A →ₗ[k] k) (v : A) :
    perturb u v = v + algebraMap k A (u v) := rfl

private theorem zero_at_value (x : A) (hx : x ∈ orderSpace V ρ 1) : ρ x = 0 := by
  have h := hx.2
  change x ∈ RingHom.ker ρ ^ 1 at h
  rw [pow_one,RingHom.mem_ker] at h
  exact h

private theorem first_coefficients (c : Fin 10 → k)
    (eq : ∀ H : A →ₗ[k] A,
      (∑ i, c (left i) • (H S.w * H (S.z i) - pf (H ∘ S.x) i)) +
      (∑ i, c (right i) • row (H ∘ S.x) (H ∘ S.z) i) = 0) :
    ∀ i, c (left i) = 0 := by
  let H := perturb ρ.toLinearMap
  have hx : H ∘ S.x = S.x := by
    funext i
    change S.x i + algebraMap k A (ρ (S.x i)) = S.x i
    rw [zero_at_value _ (S.hx i),map_zero,add_zero]
  have hz : H ∘ S.z = S.z := by
    funext i
    change S.z i + algebraMap k A (ρ (S.z i)) = S.z i
    rw [zero_at_value _ (orderSpace_anti V ρ (by decide : 1 ≤ 2) (S.hz i)),map_zero,add_zero]
  have hw : H S.w = S.w + 1 := by
    change S.w + algebraMap k A (ρ S.w) = _
    rw [S.value,map_one]
  have e (i) : H S.w * H (S.z i) - pf (H ∘ S.x) i = S.z i := by
    rw [hx,hw,show H (S.z i) = S.z i from congrFun hz i,S.minors,add_mul,one_mul]
    abel
  have h := eq H
  have es : (∑ i, c (left i) • (H S.w * H (S.z i) - pf (H ∘ S.x) i)) =
      ∑ i, c (left i) • S.z i := Finset.sum_congr rfl fun i _ => congrArg (c (left i) • ·) (e i)
  rw [es,hx,hz] at h
  simp only [S.kernel,smul_zero,Finset.sum_const_zero,add_zero] at h
  exact Fintype.linearIndependent_iff.mp S.ind (c ∘ left) h

private theorem row_increment (u : A →ₗ[k] k) (i : Fin 5) :
    row (perturb u ∘ S.x) S.z i = ∑ j, matrix (u ∘ S.x) i j • S.z j := by
  have act (j : Fin 5) :
      matrix (perturb u ∘ S.x) i j * S.z j =
        matrix S.x i j * S.z j + matrix (u ∘ S.x) i j • S.z j := by
    rw [← map_matrix,perturb_eq,add_mul,Algebra.smul_def,← map_matrix u]
  simp only [row,act,Finset.sum_add_distrib]
  rw [show (∑ j, matrix S.x i j * S.z j) = 0 from S.kernel i,zero_add]

private theorem last_coefficients (d : Fin 5 → k)
    (eq : ∀ H : A →ₗ[k] A, (∑ i, d i • row (H ∘ S.x) (H ∘ S.z) i) = 0) :
    ∀ i, d i = 0 := by
  have get (p : Directions k) (j : Fin 5) :
      (∑ i, d i * matrix (linear (aeval p S.t.x) (aeval p S.t.y) (aeval p S.t.z)) i j) = 0 := by
    let e : PlaneRing k →ₗ[k] k := (aeval p).toLinearMap
    let u := e.comp (f.lead 1)
    have hz : perturb u ∘ S.z = S.z := by
      funext i
      change perturb u (S.z i) = S.z i
      have h : u (S.z i) = 0 :=
        (congrArg e (f.lead_high 1 (S.hz i).2)).trans (map_zero e)
      rw [perturb_eq,h,map_zero,add_zero]
    have hx : u ∘ S.x = linear (aeval p S.t.x) (aeval p S.t.y) (aeval p S.t.z) := by
      change e ∘ (f.lead 1 ∘ S.x) = _
      rw [S.first,map_linear] <;> rfl
    have v := eq (perturb u)
    rw [hz] at v
    simp only [S.row_increment] at v
    rw [← hx]
    exact column_elimination S.ind d (matrix (u ∘ S.x)) v j
  have p := get S.t.p
  have q := get S.t.q
  simp only [sum_five,S.t.px,S.t.py,S.t.pz] at p
  simp only [sum_five,S.t.qx,S.t.qy,S.t.qz] at q
  intro i
  fin_cases i
  · simpa [matrix,linear] using p 3
  · simpa [matrix,linear] using p 2
  · simpa [matrix,linear] using p 1
  · simpa [matrix,linear] using p 0
  · simpa [matrix,linear] using q 0

theorem independent (p : Fin 16 → One k 8)
    (L : One k 8 →ₗ[k] A) (e : ∀ i, L (p i) = S.coords i) :
    LinearIndependent k (cutQuadrics p) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have eq := S.read_sum p L e c h
  have left_zero := S.first_coefficients c eq
  refine both (fun i => c i = 0) left_zero (S.last_coefficients (c ∘ right) ?_)
  intro H
  simpa only [left_zero,zero_smul,Finset.sum_const_zero,zero_add,Function.comp_apply]
    using eq H

theorem lift_forms {L : One k 8 →ₗ[k] A} (inj : Function.Injective L)
    (e : V = LinearMap.range L) :
    ∃ p : Fin 16 → One k 8, Submodule.span k (Set.range p) = ⊤ ∧
      (∀ i, L (p i) = S.coords i) ∧ LinearIndependent k (cutQuadrics p) := by
  have h (i : Fin 16) : ∃ x : One k 8, L x = S.coords i :=
    (show S.coords i ∈ LinearMap.range L from e.le (S.mem i))
  choose p hp using h
  refine ⟨p,?_,hp,S.independent p L hp⟩
  have gen : (Submodule.span k (Set.range p)).map L = LinearMap.range L := by
    rw [Submodule.map_span,← Set.range_comp',show (fun i => L (p i)) = S.coords from funext hp,
      S.span,e]
  refine top_unique fun x _ => ?_
  obtain ⟨y,hy,eq⟩ := gen.ge (show L x ∈ LinearMap.range L from ⟨x,rfl⟩)
  exact inj eq ▸ hy

end SpinData
end FanoThreefolds.PanelE.GenusSevenRecognition
