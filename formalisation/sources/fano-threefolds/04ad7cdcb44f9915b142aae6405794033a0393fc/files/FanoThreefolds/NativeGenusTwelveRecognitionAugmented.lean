import FanoThreefolds.PanelBGrassmannianTangentCuts

/-! A determinant on ambient equations with three extra rows. The last three
rows may be chosen freely. This gives an integral proportionality factor
without a freeness assumption on the cotangent module of the chart. -/

namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Augmented
noncomputable section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {I J L : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def act (A : Matrix J I R) (x : I → M) : J → M :=
  fun i => ∑ j, A i j • x j

theorem act_mul (A : Matrix L J R) (B : Matrix J I R) (x : I → M) :
    act (A * B) x = act A (act B x) := by
  funext i
  simp only [act,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

theorem act_smul (t : R) (A : Matrix J I R) (x : I → M) :
    act (t • A) x = t • act A x := by
  funext i
  simp only [act,Matrix.smul_apply,Pi.smul_apply,Finset.smul_sum,smul_eq_mul,mul_smul]

def stack (F : Matrix J I R) (V : Matrix L I R) : Matrix (J ⊕ L) I R :=
  Matrix.of fun i => Sum.elim (fun a => F a) (fun b => V b) i

theorem stack_mul (F : Matrix J I R) (V : Matrix L I R) (Y : Matrix I L R) :
    stack F V * Y = stack (F * Y) (V * Y) := by
  ext i j
  cases i <;> rfl

variable (e : (J ⊕ Fin 3) ≃ I)

def square (F : Matrix J I R) (V : Matrix (Fin 3) I R) :
    Matrix (J ⊕ Fin 3) (J ⊕ Fin 3) R := (stack F V).submatrix id e

def delta (F : Matrix J I R) (V : Matrix (Fin 3) I R) : R :=
  (square e F V).det

theorem square_act (F : Matrix J I R) (V : Matrix (Fin 3) I R) (x : I → M) :
    act (square e F V) (x ∘ e) = act (stack F V) x := by
  funext i
  exact Equiv.sum_comp e (fun j => stack F V i j • x j)

theorem delta_map {S : Type*} [CommRing S] (φ : R →+* S) (F : Matrix J I R)
    (V : Matrix (Fin 3) I R) :
    φ (delta e F V) = delta e (F.map φ) (V.map φ) := by
  unfold delta
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  cases i <;> rfl

private theorem cramer (F : Matrix J I R) (V W : Matrix (Fin 3) I R) :
    ∃ (C : Matrix (Fin 3) J R) (D : Matrix (Fin 3) (Fin 3) R),
      square e F W * (square e F V).adjugate =
        Matrix.fromBlocks (delta e F V • (1 : Matrix J J R)) 0 C D := by
  let A := square e F V
  let B := square e F W
  let P := B * A.adjugate
  have up (i : J) (j : J ⊕ Fin 3) :
      P (.inl i) j = (A.det • (1 : Matrix (J ⊕ Fin 3) (J ⊕ Fin 3) R)) (.inl i) j := by
    change (A * A.adjugate) (.inl i) j = _
    rw [Matrix.mul_adjugate]
  refine ⟨P.submatrix Sum.inr Sum.inl,P.submatrix Sum.inr Sum.inr,?_⟩
  change P = _
  ext i j
  cases i with
  | inl i =>
    rw [up]
    cases j <;> simp [Matrix.one_apply,A,delta]
  | inr i => cases j <;> rfl

private theorem lower_det [IsDomain R] (F : Matrix J I R) (V W : Matrix (Fin 3) I R)
    (nz : delta e F V ≠ 0) (C : Matrix (Fin 3) J R) (D : Matrix (Fin 3) (Fin 3) R)
    (eq : square e F W * (square e F V).adjugate =
      Matrix.fromBlocks (delta e F V • (1 : Matrix J J R)) 0 C D) :
    D.det = delta e F V ^ 2 * delta e F W := by
  have val := congrArg Matrix.det eq
  rw [Matrix.det_mul, Matrix.det_adjugate, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_sum, Fintype.card_fin,
    show Fintype.card J + 3 - 1 = Fintype.card J + 2 from by omega,pow_add] at val
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card J) nz)
  exact val.symm.trans (by unfold delta; ring)

private theorem lower_act (F : Matrix J I R) (V W : Matrix (Fin 3) I R)
    (x : I → M) (hz : act F x = 0)
    (C : Matrix (Fin 3) J R) (D : Matrix (Fin 3) (Fin 3) R)
    (eq : square e F W * (square e F V).adjugate =
      Matrix.fromBlocks (delta e F V • (1 : Matrix J J R)) 0 C D) :
    act D (act V x) = delta e F V • act W x := by
  let Q := Matrix.fromBlocks (delta e F V • (1 : Matrix J J R)) 0 C D
  have prod : Q * square e F V = delta e F V • square e F W := by
    unfold Q
    rw [← eq,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
    all_goals rfl
  have all := congrArg (fun A => act A (x ∘ e)) prod
  rw [act_mul,square_act,act_smul,square_act] at all
  funext i
  have h := congrFun all (Sum.inr i)
  have zero (j : J) : act (stack F V) x (.inl j) = 0 := congrFun hz j
  change (∑ j, Q (.inr i) j • act (stack F V) x j) = delta e F V • act W x i at h
  rw [Fintype.sum_sum_type] at h
  simp only [zero,smul_zero,Finset.sum_const_zero,zero_add] at h
  exact h

private theorem cross_nonzero [IsDomain R] (F : Matrix J I R) (V W : Matrix (Fin 3) I R)
    (x : I → M) (hz : act F x = 0) (ω : M [⋀^Fin 3]→ₗ[R] R) (nz : delta e F V ≠ 0) :
    delta e F W * ω (act V x) = delta e F V * ω (act W x) := by
  obtain ⟨C,D,eq⟩ := cramer e F V W
  have det := lower_det e F V W nz C D eq
  have form := congrArg ω (lower_act e F V W x hz C D eq)
  have hD : ω (act D (act V x)) = D.det • ω (act V x) :=
    PanelB.alternating_matrix_rows ω (act V x) D
  have hV : ω (delta e F V • act W x) = delta e F V ^ 3 • ω (act W x) := by
    change ω (fun i => delta e F V • act W x i) = _
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      ω.map_smul_univ (fun _ => delta e F V) (act W x)
  rw [hD,hV,smul_eq_mul,smul_eq_mul,det,pow_succ (delta e F V) 2,mul_assoc,mul_assoc] at form
  exact mul_left_cancel₀ (pow_ne_zero 2 nz) form

theorem cross [IsDomain R] (F : Matrix J I R) (V W : Matrix (Fin 3) I R)
    (x : I → M) (hz : act F x = 0) (ω : M [⋀^Fin 3]→ₗ[R] R) :
    delta e F W * ω (act V x) = delta e F V * ω (act W x) := by
  by_cases nv : delta e F V ≠ 0
  · exact cross_nonzero e F V W x hz ω nv
  by_cases nw : delta e F W ≠ 0
  · exact (cross_nonzero e F W V x hz ω nw).symm
  simp [not_ne_iff.mp nv,not_ne_iff.mp nw]

def tests [DecidableEq I] (R : Type*) [CommRing R] (v : Fin 3 → I) : Matrix (Fin 3) I R :=
  Matrix.of fun i j => if v i = j then 1 else 0

theorem act_tests [DecidableEq I] (v : Fin 3 → I) (x : I → M) :
    act (tests R v) x = x ∘ v := by
  funext i
  simp [act,tests,ite_smul]

theorem tests_map [DecidableEq I] {S : Type*} [CommRing S] (φ : R →+* S) (v : Fin 3 → I) :
    (tests R v).map φ = tests S v := by
  ext i j
  simp only [tests,Matrix.map_apply,Matrix.of_apply]
  split <;> simp

/-- It suffices that the ambient coordinate differentials span the cotangent
module and that the chosen trivialization is onto. -/
theorem exterior_span (x : I → M) (hx : Submodule.span R (Set.range x) = ⊤)
    (w : (⋀[R]^3 M) →ₗ[R] R) (onto : Function.Surjective w) :
    Submodule.span R (Set.range fun v : Fin 3 → I =>
      w (exteriorPower.ιMulti R 3 (x ∘ v))) = ⊤ := by
  have s := exteriorPower.ιMulti_span_of_span R 3 M hx
  have m := congrArg (Submodule.map w) s
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr onto,Submodule.map_span] at m
  refine top_unique (m.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  change Set.range a ⊆ Set.range x at ha
  choose v hv using fun i => (show ∃ j, x j = a i from ha (Set.mem_range_self i))
  exact ⟨v,congrArg (fun a => w (exteriorPower.ιMulti R 3 a)) (funext hv)⟩

theorem scale [IsDomain R] [DecidableEq I] (F : Matrix J I R) (x : I → M)
    (hz : act F x = 0) (ω : M [⋀^Fin 3]→ₗ[R] R)
    (gen : Submodule.span R (Set.range fun v : Fin 3 → I => ω (x ∘ v)) = ⊤) :
    ∃ r : R, ∀ V, delta e F V = r * ω (act V x) := by
  have a : (1 : R) ∈ Submodule.span R (Set.range fun v : Fin 3 → I => ω (x ∘ v)) := by
    rw [gen]; trivial
  suffices z : ∀ t ∈ Submodule.span R (Set.range fun v : Fin 3 → I => ω (x ∘ v)),
      ∃ r : R, ∀ V, delta e F V * t = r * ω (act V x) by
    simpa only [mul_one] using z 1 a
  intro t ht
  induction ht using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨v,rfl⟩ := hb
    refine ⟨delta e F (tests R v),fun V => ?_⟩
    exact (by simpa only [act_tests] using cross e F (tests R v) V x hz ω)
  | zero => exact ⟨0,fun _ => by rw [mul_zero,zero_mul]⟩
  | add y z _ _ iy iz =>
    obtain ⟨r,er⟩ := iy
    obtain ⟨s,es⟩ := iz
    exact ⟨r+s,fun V => by rw [mul_add,er,es,add_mul]⟩
  | smul a y _ ih =>
    obtain ⟨r,er⟩ := ih
    exact ⟨a*r,fun V => by rw [smul_eq_mul,mul_left_comm,er,mul_assoc]⟩

theorem scalar_ext {A : Type*} (x : A → R) (gen : Submodule.span R (Set.range x) = ⊤)
    {r s : R} (eq : ∀ a, r * x a = s * x a) : r = s := by
  have h : (1 : R) ∈ Submodule.span R (Set.range x) := by rw [gen]; trivial
  suffices v : ∀ t ∈ Submodule.span R (Set.range x), r * t = s * t by
    simpa only [mul_one] using v 1 h
  intro t ht
  induction ht using Submodule.span_induction with
  | mem y hy => obtain ⟨a,rfl⟩ := hy; exact eq a
  | zero => simp
  | add y z _ _ iy iz => rw [mul_add,mul_add,iy,iz]
  | smul a y _ ih => rw [smul_eq_mul,mul_left_comm,ih,mul_left_comm]

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Augmented
