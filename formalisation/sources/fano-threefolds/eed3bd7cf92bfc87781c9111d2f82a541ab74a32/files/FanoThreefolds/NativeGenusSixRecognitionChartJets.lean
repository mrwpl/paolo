import FanoThreefolds.NativeGenusSixRecognitionCubicProducts

/-! The order filtration at a marked genus-six point. The algebra of
sections and the three-variable Taylor expansion stay over the given field. -/

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

structure ChartOrders (V : Submodule k R) (ρ : R →ₐ[k] k) : Prop where
  dim : Module.finrank k V = 8
  one : 1 ∈ V
  square : Module.finrank k (V * V) ≤ 30
  first : Module.finrank k (R ⧸ RingHom.ker ρ^2) = 4
  second : Module.finrank k (orderSpace V ρ 2) ≤ 4
  third : Module.finrank k (orderSpace V ρ 3) ≤ 0
  primitive : Primitive V

namespace ChartOrders
variable {ρ : R →ₐ[k] k} {V : Submodule k R} (o : ChartOrders V ρ)
include o

theorem finite : FiniteDimensional k V := Module.finite_of_finrank_pos (by rw [o.dim]; decide)

theorem dim_second : Module.finrank k (orderSpace V ρ 2) = 4 := by
  letI := o.finite
  letI : Module.Finite k (R ⧸ RingHom.ker ρ^2) :=
    Module.finite_of_finrank_pos (by rw [o.first]; decide)
  let g := (Ideal.Quotient.mkₐ k (RingHom.ker ρ^2)).toLinearMap
  have eq : V ⊓ LinearMap.ker g = orderSpace V ρ 2 := by
    ext x
    exact and_congr_right fun _ => Ideal.Quotient.eq_zero_iff_mem
  have sum := rank_split V g
  rw [eq,o.dim] at sum
  have low := (Submodule.finrank_le (V.map g)).trans o.first.le
  have high := o.second
  omega

theorem no_third {x : R} (hx : x ∈ V) (h : x ∈ RingHom.ker ρ ^ 3) : x = 0 := by
  letI := o.finite
  letI := finite_orderSpace V ρ 3
  have eq : orderSpace V ρ 3 = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero o.third)
  have mem : x ∈ orderSpace V ρ 3 := ⟨hx,h⟩
  rw [eq] at mem
  exact mem

theorem dim_first : Module.finrank k (orderSpace V ρ 1) = 7 := by
  letI := o.finite
  have h := order_one_rank V ρ o.one
  rw [o.dim] at h
  omega

variable [CharZero k] (f : Frame ρ)

theorem leading_first : f.leading V 1 = homogeneousSubmodule (Fin 3) k 1 := by
  letI := o.finite
  apply Submodule.eq_of_le_of_finrank_le (f.leading_le V 1)
  have dim : Module.finrank k (homogeneousSubmodule (Fin 3) k 1) = 3 := by
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have a := order_one_rank V ρ o.one
  have b := f.leading_rank V 1
  rw [o.dim] at a
  rw [o.dim_second] at b
  have full : Module.finrank k (f.leading V 1) = 3 := by omega
  exact dim.le.trans full.ge

theorem leading_second : Module.finrank k (f.leading V 2) = 4 := by
  letI := o.finite
  have eq := f.leading_rank V 2
  rw [o.dim_second] at eq
  have high : Module.finrank k (orderSpace V ρ (2+1)) ≤ 0 := o.third
  omega

theorem product_second :
    f.leading (V*V) 2 = homogeneousSubmodule (Fin 3) k 2 := by
  apply le_antisymm (f.leading_le _ _)
  have h := f.leading_product V V 1 1
  rw [o.leading_first f,← pow_two,homogeneousSubmodule_one_pow] at h
  exact h

include f in
theorem product_third_rank :
    Module.finrank k (orderSpace (V*V) ρ 3) ≤ 20 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  have one : (1 : R) ∈ V*V := (one_mul (1 : R)) ▸ Submodule.mul_mem_mul o.one o.one
  have sub : V ≤ V*V := fun x hx => (mul_one x) ▸ Submodule.mul_mem_mul hx o.one
  have first : f.leading (V*V) 1 = homogeneousSubmodule (Fin 3) k 1 :=
    le_antisymm (f.leading_le _ _) ((o.leading_first f).ge.trans (f.leading_mono sub 1))
  have eq₀ := order_one_rank (V*V) ρ one
  have eq₁ := f.leading_rank (V*V) 1
  have eq₂ := f.leading_rank (V*V) 2
  rw [first,finrank_homogeneousSubmodule,Fintype.card_fin] at eq₁
  rw [o.product_second f,finrank_homogeneousSubmodule,Fintype.card_fin] at eq₂
  change 3 + Module.finrank k (orderSpace (V*V) ρ 2) = _ at eq₁
  change 6 + Module.finrank k (orderSpace (V*V) ρ 3) = _ at eq₂
  have high := o.square
  omega

variable [IsAlgClosed k] (free : FreeQuadrics (f.leading V 2))
include free

theorem product_third : f.leading (V*V) 3 = Forms k 3 := by
  have sub := f.leading_product V V 1 2
  rw [o.leading_first f] at sub
  exact le_antisymm (f.leading_le _ _)
    ((cubics_full (f.leading_le V 2) (o.leading_second f).ge free).ge.trans sub)

theorem fourth_bound : Module.finrank k (orderSpace (V*V) ρ 4) ≤ 10 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  have e := f.leading_rank (V*V) 3
  rw [o.product_third f free,forms_rank_three] at e
  have h := o.product_third_rank f
  exact Nat.le_of_add_le_add_left
    (show 10 + Module.finrank k (orderSpace (V*V) ρ 4) ≤ 10 + 10 from e.le.trans h)

/-- Primitivity forces the ten independent quadratic products of double
sections. The first four jets leave room for exactly these products. -/
theorem square_data [IsDomain R] :
    let U := orderSpace V ρ 2
    U*U = orderSpace (V*V) ρ 4 ∧ Module.finrank k (U*U : Submodule k R) = 10 := by
  intro U
  letI := o.finite
  letI : FiniteDimensional k U := finite_orderSpace V ρ 2
  letI := finite_product (V := V) (U := V)
  letI := finite_orderSpace (V*V) ρ 4
  have lo : 10 ≤ Module.finrank k (U*U : Submodule k R) := by
    have low := exchange_rank U (primitive_exchanges o.primitive (orderSpace_le V ρ 2)) o.dim_second.ge
    rw [show Module.finrank k U = 4 from o.dim_second] at low
    exact low
  have hi := o.fourth_bound f free
  have eq : U*U = orderSpace (V*V) ρ 4 :=
    Submodule.eq_of_le_of_finrank_le (order_product V V ρ 2 2) (hi.trans lo)
  exact ⟨eq,le_antisymm (by rw [eq]; exact hi) lo⟩

end ChartOrders

open GenusBound.Projection
attribute [local instance] MvPolynomial.gradedAlgebra

variable [CharZero k] [IsDomain R] {ρ : R →ₐ[k] k}

private theorem polar_test (f : Frame ρ)
    (L : One k 7 →ₗ[k] R) (w : Fin 8 → R) (acts : ∀ x, L x = aeval w x.val)
    (p : Fin 3 → k) (base : ∀ P ∈ f.leading (LinearMap.range L) 2, aeval p P = 0)
    (F : polyGrading k 7 2) (zero : aeval w F.val = 0) :
    let b := fun i => aeval p (f.lead 1 (w i))
    aeval b F.val = 0 ∧ directional (fun t => ρ (w t)) b F.val = 0 := by
  let x := fun i => ρ (w i)
  let u := fun i => w i - algebraMap k R (x i)
  let b := fun i => aeval p (f.lead 1 (w i))
  have center (i) : u i ∈ RingHom.ker ρ ^ 1 := by
    rw [pow_one]
    change ρ (w i - algebraMap k R (x i)) = 0
    rw [map_sub,ρ.commutes,Algebra.algebraMap_self_apply]
    exact sub_self _
  have eq (i) : f.lead 1 (u i) = f.lead 1 (w i) := by
    unfold u
    rw [map_sub,f.lead_one_const,sub_zero]
  have hit : aeval x F.val = 0 :=
    (comp_aeval_apply w ρ _).symm.trans ((congrArg ρ zero).trans (map_zero ρ))
  let P := polarForm x F
  obtain ⟨same,rel⟩ := divided_polar x F hit w u 1 1 one_ne_zero
    (by intro i; unfold u; ring) zero
  simp only [one_mul] at same rel
  have val : L P = aeval u P.val := (acts P).trans same
  have neg : aeval u F.val = -L P := by
    rw [val]
    exact eq_neg_of_add_eq_zero_right rel
  obtain ⟨mem,leadF⟩ := f.substitute 1 u center F.property
  have high : L P ∈ RingHom.ker ρ ^ 2 := by
    rw [neg] at mem
    exact neg_mem_iff.mp mem
  have zeroL : f.lead 1 (L P) = 0 := f.lead_high 1 high
  have leading : f.lead 2 (aeval u F.val) ∈ f.leading (LinearMap.range L) 2 :=
    ⟨aeval u F.val,⟨by rw [neg]; exact (LinearMap.range L).neg_mem (LinearMap.mem_range_self L P),mem⟩,rfl⟩
  constructor
  · have eqF : f.lead 2 (aeval u F.val) = aeval (fun i => f.lead 1 (w i)) F.val := by
      simp only [eq] at leadF
      exact leadF
    exact (comp_aeval_apply (fun i => f.lead 1 (w i)) (aeval p) F.val).symm.trans
      ((congrArg (aeval p) eqF.symm).trans (base _ leading))
  · have direct : aeval b P.val = directional x b F.val := polar_direction x F b
    rw [val,read_linear _ _ P.property] at zeroL
    simp only [eq] at zeroL
    exact direct.symm.trans ((comp_aeval_apply (fun i => f.lead 1 (w i)) (aeval p) P.val).symm.trans
      ((congrArg (aeval p) zeroL).trans (map_zero _)))

/-- Exclusion of tangent directions in the quadrics at the mark rules
out any common zero of the leading ternary quadrics. -/
theorem free_of_tangent (f : Frame ρ)
    (L : One k 7 →ₗ[k] R) (w : Fin 8 → R) (acts : ∀ x, L x = aeval w x.val)
    (o : ChartOrders (LinearMap.range L) ρ) (a : Fin 8) (one : w a = 1)
    (F : Fin 6 → polyGrading k 7 2) (van : ∀ i, aeval w (F i).val = 0)
    (avoid : ∀ b : Fin 8 → k, b a = 0 → (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional (fun t => ρ (w t)) b (F i).val = 0) → b = 0) :
    FreeQuadrics (f.leading (LinearMap.range L) 2) := by
  intro p base
  let b := fun i => aeval p (f.lead 1 (w i))
  have test (i) := polar_test f L w acts p base (F i) (van i)
  have pivot : b a = 0 := by
    simp [b,one,f.lead_one]
  have z := avoid b pivot (fun i => (test i).1) (fun i => (test i).2)
  funext i
  have mem : MvPolynomial.X i ∈ f.leading (LinearMap.range L) 1 := by
    rw [o.leading_first f]
    exact isHomogeneous_X k i
  obtain ⟨x,hx,ex⟩ := mem
  obtain ⟨T,rfl⟩ := hx.1
  rw [acts,read_linear _ _ T.property] at ex
  have hit : aeval b T.val = p i :=
    (comp_aeval_apply (fun j => f.lead 1 (w j)) (aeval p) T.val).symm.trans
      ((congrArg (aeval p) ex).trans (aeval_X p i))
  rw [z] at hit
  exact hit.symm.trans (by
    have h := evaluate_in (fun _ : Fin 8 => (0 : k)) (⊥ : Submodule k k)
      (fun _ => Submodule.zero_mem _) T.property
    rw [pow_one] at h
    exact h)

end FanoThreefolds.PanelE.GenusSixRecognition
