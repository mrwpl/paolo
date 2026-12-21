import FanoThreefolds.NativeGenusBoundCubicRelations

open Matrix Module

universe u v
namespace FanoThreefolds.PanelE.GenusEightRecognition.Adjugate

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]

variable {V : Type u} [AddCommGroup V] [Module k V]

abbrev Vec (k : Type u) := Fin 3 → k

def wedge (x y : Vec k) : Vec k :=
  ![x 1*y 2 - x 2*y 1, x 2*y 0 - x 0*y 2, x 0*y 1 - x 1*y 0]

theorem wedge_self (x : Vec k) : wedge x x = 0 := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases h with rfl | rfl | rfl <;> simp [wedge,mul_comm]

theorem wedge_smul (x y : Vec k) (r : k) : wedge x (r • y) = r • wedge x y := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases h with rfl | rfl | rfl <;> simp [wedge] <;> ring

theorem wedge_surjective (v : Vec k) : ∃ x y, wedge x y = v := by
  by_cases nz : v 0 = 0
  · by_cases m : v 1 = 0
    · refine ⟨![1,0,0],![0,v 2,0],?_⟩
      funext i
      have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
      rcases h with rfl | rfl | rfl <;> simp [wedge,nz,m]
    · refine ⟨![0,-v 2 / v 1,1],![v 1,0,0],?_⟩
      funext i
      have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
      rcases h with rfl | rfl | rfl <;> simp [wedge,nz,div_mul_cancel₀ _ m,mul_div_cancel₀ _ m]
  · refine ⟨![-v 1 / v 0,1,0],![-v 2,0,v 0],?_⟩
    funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    rcases h with rfl | rfl | rfl <;> simp [wedge,div_mul_cancel₀ _ nz,mul_div_cancel₀ _ nz]

private def axis (k : Type u) [Field k] (i : Fin 3) : Vec k := Pi.single i 1
private def left (k : Type u) [Field k] : Fin 3 → Vec k :=
  ![axis k 1,axis k 2,axis k 0]
private def right (k : Type u) [Field k] : Fin 3 → Vec k :=
  ![axis k 2,axis k 0,axis k 1]

private theorem components (x : Vec k) :
    ∑ i, x i • axis k i = x := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [axis]
  · intro i _ ne
    simp [axis,Pi.single_apply,ne,Ne.symm ne]
  · intro not_mem
    exact (not_mem (Finset.mem_univ _)).elim

set_option maxHeartbeats 700000 in
private theorem wedge_extend (D : Vec k →ₗ[k] Vec k →ₗ[k] W)
    (alt : ∀ a, D a a = 0) (x y : Vec k) :
    Fintype.linearCombination k (fun i => D (left k i) (right k i)) (wedge x y) = D x y := by
  have skew (a b) : D b a = -D a b := by
    have h := alt (b+a)
    simp only [map_add,LinearMap.add_apply,alt,add_zero,zero_add] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  change (∑ i, wedge x y i • D (left k i) (right k i)) = _
  conv_rhs => rw [← components x,← components y]
  simp only [Fin.sum_univ_three,wedge,left,right,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,alt,
    skew (axis k 1) (axis k 2),skew (axis k 2) (axis k 0),skew (axis k 0) (axis k 1)]
  module

variable (μ : V →ₗ[k] V →ₗ[k] W) (A : Vec k →ₗ[k] Vec k →ₗ[k] V)

noncomputable def minorForm (c d : Vec k) : Vec k →ₗ[k] Vec k →ₗ[k] W where
  toFun a :=
    { toFun := fun b => μ (A a c) (A b d) - μ (A a d) (A b c)
      map_add' := by
        intro b b'
        simp only [map_add,LinearMap.add_apply]
        abel
      map_smul' := by
        intro r b
        simp only [map_smul,LinearMap.smul_apply,smul_sub,RingHom.id_apply] }
  map_add' := by
    intro a a'
    apply LinearMap.ext
    intro b
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,LinearMap.add_apply]
    abel
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro b
    simp only [LinearMap.coe_mk,AddHom.coe_mk,map_smul,LinearMap.smul_apply,smul_sub,RingHom.id_apply]

/-- The induced product on the second exterior power, in oriented coordinates. -/
noncomputable def minors : Vec k →ₗ[k] Vec k →ₗ[k] W :=
  Fintype.linearCombination k fun i => Fintype.linearCombination k fun j =>
    minorForm μ A (left k j) (right k j) (left k i) (right k i)

theorem minors_wedge (sym : ∀ x y, μ x y = μ y x) (sa : ∀ a b, A a b = A b a)
    (x y z w : Vec k) :
    minors μ A (wedge x y) (wedge z w) =
      μ (A x z) (A y w) - μ (A x w) (A y z) := by
  have alt (c d a) : minorForm μ A c d a a = 0 :=
    sub_eq_zero.mpr (sym _ _)
  have trans (a b c d) : minorForm μ A c d a b = minorForm μ A a b c d := by
    change μ (A a c) (A b d) - μ (A a d) (A b c) =
      μ (A c a) (A d b) - μ (A c b) (A d a)
    rw [sa a c,sa b d,sa a d,sa b c,sym (A d a)]
  change (∑ i, wedge x y i • Fintype.linearCombination k
    (fun j => minorForm μ A (left k j) (right k j) (left k i) (right k i))) (wedge z w) = _
  rw [LinearMap.sum_apply]
  have row (i) :
      Fintype.linearCombination k
        (fun j => minorForm μ A (left k j) (right k j) (left k i) (right k i)) (wedge z w) =
      minorForm μ A z w (left k i) (right k i) := by
    rw [trans (left k i) (right k i) z w]
    have h (j) := trans (left k i) (right k i) (left k j) (right k j)
    rw [show (fun j => minorForm μ A (left k j) (right k j) (left k i) (right k i)) =
      (fun j => minorForm μ A (left k i) (right k i) (left k j) (right k j)) from funext h]
    exact wedge_extend _ (alt (left k i) (right k i)) z w
  simp only [LinearMap.smul_apply,row]
  exact wedge_extend (minorForm μ A z w) (alt z w) x y

theorem minors_symm (sym : ∀ x y, μ x y = μ y x) (sa : ∀ a b, A a b = A b a)
    (v t : Vec k) : minors μ A v t = minors μ A t v := by
  obtain ⟨a,b,rfl⟩ := wedge_surjective v
  obtain ⟨c,d,rfl⟩ := wedge_surjective t
  rw [minors_wedge μ A sym sa, minors_wedge μ A sym sa,
    sa a c,sa b d,sa a d,sa b c,sym (A d a)]

/-- A rank-one equality of products in the original primitive polarization
precludes any zero divisor for the product on exterior squares. -/
theorem minors_avoid (prim : GenusBound.Products.ProductIdentity μ)
    (sym : ∀ x y, μ x y = μ y x) (sa : ∀ a b, A a b = A b a)
    (cancel : ∀ x, x ≠ 0 → Function.Injective (A x))
    (u v : Vec k) (zero : minors μ A u v = 0) : u = 0 ∨ v = 0 := by
  obtain ⟨a,b,rfl⟩ := wedge_surjective u
  obtain ⟨c,d,rfl⟩ := wedge_surjective v
  rw [minors_wedge μ A sym sa,sub_eq_zero] at zero
  by_cases za : a = 0
  · left
    subst a
    funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    rcases h with rfl | rfl | rfl <;> simp [wedge]
  by_cases zc : c = 0
  · right
    subst c
    funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    rcases h with rfl | rfl | rfl <;> simp [wedge]
  rcases GenusBound.Products.exchange_of_product_identity prim zero with left | right
  · obtain ⟨r,eq⟩ := Submodule.mem_span_singleton.mp left
    have ed : r • c = d := cancel a za ((A a).map_smul r c |>.trans eq)
    right
    rw [← ed,wedge_smul,wedge_self,smul_zero]
  · obtain ⟨r,eq⟩ := Submodule.mem_span_singleton.mp right
    rw [sa a c,sa b c] at eq
    have eb : r • a = b := cancel c zc ((A c).map_smul r a |>.trans eq)
    left
    rw [← eb,wedge_smul,wedge_self,smul_zero]

end FanoThreefolds.PanelE.GenusEightRecognition.Adjugate
