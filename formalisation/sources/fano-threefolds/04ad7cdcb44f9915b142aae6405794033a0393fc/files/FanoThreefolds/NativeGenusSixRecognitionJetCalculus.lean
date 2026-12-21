import FanoThreefolds.NativeGenusTenRecognitionSpace
import FanoThreefolds.NativeGenusBoundWedgeProduct
import FanoThreefolds.NativeGenusBoundMarkJets
import FanoThreefolds.LowGenusSmoothAffinePoint
import FanoThreefolds.NativeGenusBoundPolarForms
import FanoThreefolds.PanelBLinearSubstitution

/-! Local differential frames and the graded pieces of the maximal ideal.
The primitive division laws use the genus-ten space interface verbatim. -/

section ChartSpace
universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

abbrev PlaneRing (k : Type u) [Field k] := GenusTenRecognition.PlaneRing k

abbrev Primitive {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
    (V : Submodule k R) := GenusTenRecognition.Primitive V

end FanoThreefolds.PanelE.GenusSixRecognition
end ChartSpace

section DifferentialFrame

/-! Three parameters at a smooth rational point and global vector fields dual at the point. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]

structure Frame (ρ : A →ₐ[k] k) where
  a : Fin 3 → A
  D : Fin 3 → Derivation k A A
  van : ∀ i, ρ (a i) = 0
  coord : ∀ i j, ρ (D i (a j)) = if j = i then 1 else 0
  detect : ∀ x, ρ x = 0 → (∀ i, ρ (D i x) = 0) → x ∈ RingHom.ker ρ ^ 2

private theorem cotangent_frame {V : Type v} [AddCommGroup V] [Module k V]
    (g : V →ₗ[k] k) (sur : Function.Surjective g) (dim : Module.finrank k V = 4) :
    ∃ (v : Fin 3 → V) (L : Fin 3 → V →ₗ[k] k),
      (∀ i, g (v i) = 0) ∧ (∀ i j, L i (v j) = if j = i then 1 else 0) ∧
      ∀ x, g x = 0 → (∀ i, L i x = 0) → x = 0 := by
  letI : Module.Finite k V := Module.finite_of_finrank_pos (by omega)
  have r := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_self] at r
  let K := LinearMap.ker g
  have rk : Module.finrank k K = 3 := by unfold K; omega
  let b : K ≃ₗ[k] (Fin 3 → k) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [rk])
  obtain ⟨h,inv⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have left (z : K) : h (K.subtype z) = z := LinearMap.congr_fun inv z
  refine ⟨fun j => K.subtype (b.symm (Pi.single j 1)),
    fun i => (LinearMap.proj i).comp (b.toLinearMap.comp h), fun i => (b.symm (Pi.single i 1)).property,
    fun i j => ?_, fun x hx hh => ?_⟩
  · change b (h (K.subtype (b.symm (Pi.single j 1)))) i = _
    rw [left,b.apply_symm_apply]
    simp [Pi.single_apply,eq_comm]
  · let z : K := ⟨x,hx⟩
    have zero : b (h (K.subtype z)) = 0 := funext hh
    rw [left] at zero
    exact congrArg K.subtype (b.injective (zero.trans (map_zero b).symm))

private theorem lift_field [Algebra.FormallySmooth k A] (ρ : A →ₐ[k] k)
    (δ : A →ₗ[k] k) (one : δ 1 = 0)
    (prod : ∀ a b : A, δ (a*b) = ρ a * δ b + δ a * ρ b) :
    ∃ X : Derivation k A A, ∀ a, ρ (X a) = δ a := by
  letI : Algebra A k := ρ.toRingHom.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq (fun c => (ρ.commutes c).symm)
  let d : Derivation k A k :=
    { toLinearMap := δ
      map_one_eq_zero' := one
      leibniz' := fun a b => (prod a b).trans (by
        change ρ a * δ b + δ a * ρ b = ρ a * δ b + ρ b * δ a
        rw [mul_comm (δ a)]) }
  let π : A →ₗ[A] k :=
    { toFun := ρ
      map_add' := map_add ρ
      map_smul' := fun a b => map_mul ρ a b }
  have sur : Function.Surjective π := fun t => ⟨algebraMap k A t,ρ.commutes t⟩
  obtain ⟨G,hG⟩ := Module.projective_lifting_property π d.liftKaehlerDifferential sur
  refine ⟨G.compDer (KaehlerDifferential.D k A),fun a => ?_⟩
  exact (LinearMap.congr_fun hG (KaehlerDifferential.D k A a)).trans
    (Derivation.liftKaehlerDifferential_comp_D d a)

private theorem lift_coordinate [Algebra.FormallySmooth k A] (ρ : A →ₐ[k] k)
    (L : (A ⧸ RingHom.ker ρ ^ 2) →ₗ[k] k) :
    ∃ X : Derivation k A A, ∀ a, ρ a = 0 →
      ρ (X a) = L (Ideal.Quotient.mk (RingHom.ker ρ ^ 2) a) := by
  let m := RingHom.ker ρ
  let J := A ⧸ m^2
  let p := Ideal.Quotient.mkₐ k (m^2)
  let D (a : A) := L (p a) - ρ a * L 1
  have prod (a b : A) : D (a*b) = ρ a * D b + D a * ρ b := by
    have mem (t : A) : t - algebraMap k A (ρ t) ∈ m := by
      change ρ (t - algebraMap k A (ρ t)) = 0
      rw [map_sub,ρ.commutes,Algebra.algebraMap_self_apply,sub_self]
    have zero : p ((a - algebraMap k A (ρ a)) * (b - algebraMap k A (ρ b))) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_two]
      exact Ideal.mul_mem_mul (mem a) (mem b)
    have eq : p (a*b) = ρ a • p b + ρ b • p a - (ρ a * ρ b) • (1 : J) := by
      rw [map_mul,map_sub,map_sub,p.commutes,p.commutes] at zero
      rw [map_mul,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,mul_one]
      exact sub_eq_zero.mp ((show p a * p b -
          (algebraMap k J (ρ a) * p b + algebraMap k J (ρ b) * p a -
          algebraMap k J (ρ a) * algebraMap k J (ρ b)) =
          (p a - algebraMap k J (ρ a)) * (p b - algebraMap k J (ρ b)) by ring).trans zero)
    unfold D
    rw [eq,map_sub,map_add,map_smul,map_smul,map_smul,map_mul ρ]
    simp only [smul_eq_mul]
    ring
  let δ := L.comp p.toLinearMap - ρ.toLinearMap.smulRight (L 1)
  have one : δ 1 = 0 := by
    change L (p 1) - ρ 1 * L 1 = 0
    rw [map_one p,map_one ρ,one_mul,sub_self]
  obtain ⟨X,h⟩ := lift_field ρ δ one prod
  refine ⟨X,fun a ha => (h a).trans ?_⟩
  change L (p a) - ρ a * L 1 = L (p a)
  rw [ha,zero_mul,sub_zero]

theorem exists_frame [Algebra.FormallySmooth k A] (ρ : A →ₐ[k] k)
    (dim : Module.finrank k (A ⧸ RingHom.ker ρ^2) = 4) : Nonempty (Frame ρ) := by
  let m := RingHom.ker ρ
  let χ := Ideal.Quotient.liftₐ (m^2) ρ (fun a h =>
    RingHom.mem_ker.mp (show a ∈ m from Ideal.pow_le_self (by decide : 2 ≠ 0) h))
  have sur : Function.Surjective χ.toLinearMap := fun t =>
    ⟨algebraMap k _ t,χ.commutes t⟩
  obtain ⟨v,L,van,coord,sep⟩ := cotangent_frame χ.toLinearMap sur dim
  choose a ha using fun j => Ideal.Quotient.mk_surjective (v j)
  choose D hD using fun i => lift_coordinate ρ (L i)
  have zero (i) : ρ (a i) = 0 := by
    change χ.toLinearMap (Ideal.Quotient.mk (m^2) (a i)) = 0
    rw [ha i,van]
  refine ⟨⟨a,D,zero,fun i j => ?_,fun x hx H => ?_⟩⟩
  · rw [hD i _ (zero j),ha j,coord]
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact sep _ hx (fun i => (hD i x hx).symm.trans (H i))

end FanoThreefolds.PanelE.GenusSixRecognition

end DifferentialFrame

section Orders

/-! The order filtration of the affine space of hyperplane readings. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

abbrev orderSpace (V : Submodule k R) (ρ : R →ₐ[k] k) (n : ℕ) : Submodule k R :=
  V ⊓ ((RingHom.ker ρ)^n : Ideal R).restrictScalars k

theorem mem_orderSpace (V : Submodule k R) (ρ : R →ₐ[k] k) (n : ℕ) (x : R) :
    x ∈ orderSpace V ρ n ↔ x ∈ V ∧ x ∈ RingHom.ker ρ^n := Iff.rfl

theorem orderSpace_le (V : Submodule k R) (ρ : R →ₐ[k] k) (n : ℕ) :
    orderSpace V ρ n ≤ V := inf_le_left

theorem orderSpace_anti (V : Submodule k R) (ρ : R →ₐ[k] k) {m n : ℕ} (h : m ≤ n) :
    orderSpace V ρ n ≤ orderSpace V ρ m :=
  fun _ hx => ⟨hx.1,Ideal.pow_le_pow_right h hx.2⟩

theorem finite_orderSpace (V : Submodule k R) [FiniteDimensional k V] (ρ : R →ₐ[k] k) (n : ℕ) :
    FiniteDimensional k (orderSpace V ρ n) :=
  Submodule.finiteDimensional_of_le (orderSpace_le V ρ n)

theorem order_bound (V : Submodule k R) [FiniteDimensional k V] (ρ : R →ₐ[k] k)
    (r d : ℕ) {B : Type*} [AddCommGroup B] [Module k B] (A : B →ₗ[k] R)
    (inc : LinearMap.range A ≤ V)
    (cov : ∀ z ∈ V, z ∈ RingHom.ker ρ ^ r → z ∈ LinearMap.range A)
    (high : (Module.finrank k (LinearMap.range A) : ℤ) ≤ (d : ℤ)) :
    Module.finrank k (orderSpace V ρ r) ≤ d := by
  letI : FiniteDimensional k (LinearMap.range A) := Submodule.finiteDimensional_of_le inc
  have sub : orderSpace V ρ r ≤ LinearMap.range A := fun z h => cov z h.1 h.2
  exact (Submodule.finrank_mono sub).trans (Int.ofNat_le.mp high)

end FanoThreefolds.PanelE.GenusSixRecognition
end Orders

section JetSeries

/-! Leading forms in the regular affine chart.  Only the values of the
vector fields at the centre matter, so no commutation assumption is needed. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition.Frame

open MvPolynomial
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
variable {ρ : R →ₐ[k] k}

theorem lowers (D : Derivation k R R) {m : Ideal R} (n : ℕ) {x : R}
    (hx : x ∈ m^(n+1)) : D x ∈ m^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [D.leibniz,smul_eq_mul,smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ ha
      · rw [mul_comm,pow_succ]
        exact Ideal.mul_mem_mul (ih ha) hb
    · intro a b ha hb
      rw [map_add]
      exact Ideal.add_mem _ ha hb

variable (f : Frame ρ)

noncomputable def lead : ℕ → R →ₗ[k] PlaneRing k
  | 0 => (Algebra.linearMap k (PlaneRing k)).comp ρ.toLinearMap
  | n+1 => ((n : k) + 1)⁻¹ •
      ∑ i, (LinearMap.mulLeft k (MvPolynomial.X i : PlaneRing k)).comp
        ((lead n).comp (f.D i).toLinearMap)

theorem lead_zero (x : R) : f.lead 0 x = C (ρ x) := rfl

theorem lead_succ (n : ℕ) (x : R) :
    f.lead (n+1) x = ((n : k)+1)⁻¹ •
      ∑ i, MvPolynomial.X i * f.lead n (f.D i x) := by
  rw [lead,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

theorem lead_homogeneous (n : ℕ) (x : R) : (f.lead n x).IsHomogeneous n := by
  induction n generalizing x with
  | zero => rw [f.lead_zero]; exact isHomogeneous_C _ _
  | succ n ih =>
    rw [f.lead_succ,MvPolynomial.smul_eq_C_mul]
    apply IsHomogeneous.C_mul
    apply IsHomogeneous.sum
    intro i _
    rw [mul_comm]
    exact (ih _).mul (isHomogeneous_X k i)

theorem lead_high (n : ℕ) {x : R} (h : x ∈ RingHom.ker ρ^(n+1)) :
    f.lead n x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_one] at h
    rw [f.lead_zero,RingHom.mem_ker.mp h,map_zero]
  | succ n ih =>
    rw [f.lead_succ,Finset.sum_eq_zero (fun i _ =>
      (congrArg (fun z : PlaneRing k => MvPolynomial.X i * z)
        (ih (lowers (f.D i) (n+1) h))).trans (mul_zero _)),smul_zero]

theorem lead_one (x : R) :
    f.lead 1 x = ∑ i, MvPolynomial.X i * C (ρ (f.D i x)) := by
  rw [f.lead_succ 0]
  simp only [Nat.cast_zero,zero_add,inv_one,one_smul,f.lead_zero]

theorem lead_parameter (i : Fin 3) : f.lead 1 (f.a i) = MvPolynomial.X i := by
  rw [f.lead_one]
  simp [f.coord]

theorem lead_scaled (m : ℕ) (x : R) {y : R} (hy : y ∈ RingHom.ker ρ ^ m) :
    f.lead m (x*y) = f.lead 0 x * f.lead m y := by
  have hx : x - algebraMap k R (ρ x) ∈ RingHom.ker ρ := by
    change ρ (x - algebraMap k R (ρ x)) = 0
    rw [map_sub,ρ.commutes,Algebra.algebraMap_self_apply,sub_self]
  have h : (x - algebraMap k R (ρ x))*y ∈ RingHom.ker ρ ^ (m+1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hx hy
  have eq := f.lead_high m h
  rw [sub_mul,← Algebra.smul_def,map_sub,map_smul,MvPolynomial.smul_eq_C_mul] at eq
  exact sub_eq_zero.mp eq

variable [CharZero k]

theorem lead_eq_sum (n : ℕ) (x : R) :
    ((n : k)+1) • f.lead (n+1) x =
      ∑ i, MvPolynomial.X i * f.lead n (f.D i x) := by
  have nz : (n : k)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [f.lead_succ,smul_inv_smul₀ nz]

private theorem lead_mul_aux (N : ℕ) :
    ∀ (n m : ℕ), n+m = N → ∀ x y : R,
      x ∈ RingHom.ker ρ ^ n → y ∈ RingHom.ker ρ ^ m →
      f.lead (n+m) (x*y) = f.lead n x * f.lead m y := by
  induction N with
  | zero =>
    intro n m e x y hx hy
    have hn : n = 0 := by omega
    subst n
    rw [zero_add]
    exact f.lead_scaled m x hy
  | succ N ih =>
    intro n m e x y hx hy
    cases n with
    | zero =>
      rw [zero_add]
      exact f.lead_scaled m x hy
    | succ n =>
      cases m with
      | zero =>
        rw [add_zero,mul_comm,f.lead_scaled _ y hx,mul_comm]
      | succ m =>
        let t := n+1+m
        have nz : (t : k)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
        apply (smul_right_injective (M := PlaneRing k) nz)
        change ((t : k)+1) • f.lead (t+1) (x*y) = _
        rw [f.lead_eq_sum t]
        have eq (i) : MvPolynomial.X i * f.lead t (f.D i (x*y)) =
            f.lead (n+1) x * (MvPolynomial.X i * f.lead m (f.D i y)) +
            (MvPolynomial.X i * f.lead n (f.D i x)) * f.lead (m+1) y := by
          rw [(f.D i).leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,map_add,
            ih (n+1) m (by omega) x _ hx (lowers _ m hy)]
          have tm : t = n + (m+1) := by unfold t; omega
          rw [tm,ih n (m+1) (by omega) _ y (lowers _ n hx) hy]
          ring
        simp_rw [eq]
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
          ← f.lead_eq_sum,← f.lead_eq_sum,mul_smul_comm,smul_mul_assoc,← add_smul]
        have add : ((m : k)+1) + ((n : k)+1) = (t : k)+1 := by
          unfold t
          push_cast
          ring
        rw [add]

theorem lead_mul {n m : ℕ} {x y : R} (hx : x ∈ RingHom.ker ρ ^ n)
    (hy : y ∈ RingHom.ker ρ ^ m) :
    f.lead (n+m) (x*y) = f.lead n x * f.lead m y :=
  f.lead_mul_aux _ n m rfl x y hx hy

end FanoThreefolds.PanelE.GenusSixRecognition.Frame

end JetSeries

section LeadDetection

/-! The leading form recovers the class modulo the next power of the
maximal ideal. Its variables are realized by the chosen local parameters. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition.Frame

open MvPolynomial
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
variable {ρ : R →ₐ[k] k} (f : Frame ρ)

theorem eval_one (x : R) :
    aeval f.a (f.lead 1 x) = ∑ i, ρ (f.D i x) • f.a i := by
  rw [f.lead_one,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,aeval_X,aeval_C,Algebra.smul_def,mul_comm]

theorem approx_one {x : R} (hx : x ∈ RingHom.ker ρ) :
    x - aeval f.a (f.lead 1 x) ∈ RingHom.ker ρ ^ 2 := by
  rw [f.eval_one]
  apply f.detect
  · simp only [map_sub,map_sum,map_smul,f.van,smul_zero,Finset.sum_const_zero,sub_zero]
    exact hx
  · intro i
    simp [map_sum,f.coord]

variable [CharZero k]

theorem approx (n : ℕ) {x : R} (hx : x ∈ RingHom.ker ρ ^ n) :
    x - aeval f.a (f.lead n x) ∈ RingHom.ker ρ ^ (n+1) := by
  let m := RingHom.ker ρ
  induction n generalizing x with
  | zero =>
    rw [f.lead_zero,aeval_C,pow_one]
    change ρ (x - algebraMap k R (ρ x)) = 0
    rw [map_sub,ρ.commutes,Algebra.algebraMap_self_apply,sub_self]
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro x hx y hy
      have hy' : y ∈ m^1 := by rw [pow_one]; exact hy
      rw [f.lead_mul hx hy',map_mul]
      let b := aeval f.a (f.lead n x)
      let c := aeval f.a (f.lead 1 y)
      have e : x*y - b*c = (x-b)*y + b*(y-c) := by ring
      rw [e]
      have hb : b ∈ m^n := by
        have sub : x-b ∈ m^n := Ideal.pow_le_pow_right (Nat.le_succ _) (ih hx)
        exact sub_sub_cancel x b ▸ (Ideal.sub_mem _ hx sub)
      apply Ideal.add_mem
      · rw [pow_succ _ (n+1)]
        exact Ideal.mul_mem_mul (ih hx) hy
      · rw [pow_add _ n 2]
        exact Ideal.mul_mem_mul hb (f.approx_one hy)
    · intro x y hx hy
      rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

theorem lead_eq_zero_iff {n : ℕ} {x : R} (hx : x ∈ RingHom.ker ρ ^ n) :
    f.lead n x = 0 ↔ x ∈ RingHom.ker ρ ^ (n+1) := by
  refine ⟨fun h => ?_,f.lead_high n⟩
  have eq := f.approx n hx
  rwa [h,map_zero,sub_zero] at eq

private theorem on_linear (L : PlaneRing k) (hl : L.IsHomogeneous 1) :
    ρ (aeval f.a L) = 0 ∧ f.lead 1 (aeval f.a L) = L := by
  change L ∈ homogeneousSubmodule (Fin 3) k 1 at hl
  rw [homogeneousSubmodule_one_eq_span_X] at hl
  refine Submodule.span_induction (p := fun z _ =>
    ρ (aeval f.a z) = 0 ∧ f.lead 1 (aeval f.a z) = z) ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨i,rfl⟩
    rw [aeval_X]
    exact ⟨f.van i,f.lead_parameter i⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add,map_add,map_add,hx.1,hy.1,hx.2,hy.2,zero_add]
    exact ⟨rfl,rfl⟩
  · intro c x _ hx
    rw [map_smul,map_smul,map_smul,hx.1,hx.2,smul_zero]
    exact ⟨rfl,rfl⟩

theorem eval_homogeneous (n : ℕ) {F : PlaneRing k} (h : F.IsHomogeneous n) :
    aeval f.a F ∈ RingHom.ker ρ ^ n ∧ f.lead n (aeval f.a F) = F := by
  induction n generalizing F with
  | zero =>
    have hy : F ∈ (1 : Submodule k (PlaneRing k)) := by
      rw [← homogeneousSubmodule_zero]
      exact h
    rw [Submodule.mem_one] at hy
    obtain ⟨c,rfl⟩ := hy
    refine ⟨by simp,?_⟩
    change f.lead 0 (aeval f.a (C c)) = C c
    rw [f.lead_zero,aeval_C,ρ.commutes,Algebra.algebraMap_self_apply]
  | succ n ih =>
    change F ∈ homogeneousSubmodule (Fin 3) k (n+1) at h
    rw [← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro G hg L hl
      obtain ⟨g,r⟩ := ih hg
      obtain ⟨l,t⟩ := f.on_linear L hl
      have hL : aeval f.a L ∈ RingHom.ker ρ ^ 1 := by rw [pow_one]; exact l
      rw [map_mul,f.lead_mul g hL,r,t]
      exact ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul g l,rfl⟩
    · intro G H hG hH
      rw [map_add,map_add,hG.2,hH.2]
      exact ⟨Ideal.add_mem _ hG.1 hH.1,rfl⟩

end FanoThreefolds.PanelE.GenusSixRecognition.Frame

end LeadDetection

section OrderRanks

/-! Ranks of the associated graded spaces of sections and products. -/

universe u v w
namespace FanoThreefolds.PanelE.GenusSixRecognition
open MvPolynomial

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

theorem rank_split {S : Type w} [AddCommGroup S] [Module k S]
    (V : Submodule k R) [FiniteDimensional k V] (g : R →ₗ[k] S) :
    Module.finrank k (V.map g) + Module.finrank k (V ⊓ LinearMap.ker g : Submodule k R) =
      Module.finrank k V := by
  have eq := (g.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq V,
    LinearMap.ker_domRestrict,Submodule.map_comap_subtype] at eq
  exact eq

theorem finite_product {V U : Submodule k R} [hv : FiniteDimensional k V]
    [hu : FiniteDimensional k U] : FiniteDimensional k (V*U : Submodule k R) :=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hv).mul (Module.Finite.iff_fg.mp hu))

variable {ρ : R →ₐ[k] k}

theorem order_mul {V U : Submodule k R} {n m : ℕ} {x y : R}
    (hx : x ∈ orderSpace V ρ n) (hy : y ∈ orderSpace U ρ m) :
    x*y ∈ orderSpace (V*U) ρ (n+m) :=
  ⟨Submodule.mul_mem_mul hx.1 hy.1,by rw [pow_add]; exact Ideal.mul_mem_mul hx.2 hy.2⟩

theorem order_one_rank (V : Submodule k R) [FiniteDimensional k V] (ρ : R →ₐ[k] k) (one : 1 ∈ V) :
    1 + Module.finrank k (orderSpace V ρ 1) = Module.finrank k V := by
  have eq : V ⊓ LinearMap.ker ρ.toLinearMap = orderSpace V ρ 1 := by
    unfold orderSpace
    rw [pow_one]
    rfl
  have full : V.map ρ.toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact ⟨x • (1:R),V.smul_mem _ one,by
      change ρ (x • (1:R)) = x
      rw [map_smul,map_one,smul_eq_mul,mul_one]⟩
  have e := rank_split V ρ.toLinearMap
  rw [eq,full,finrank_top,Module.finrank_self] at e
  exact e

namespace Frame
variable (f : Frame ρ)

noncomputable def leading (V : Submodule k R) (n : ℕ) : Submodule k (PlaneRing k) :=
  (orderSpace V ρ n).map (f.lead n)

theorem leading_le (V : Submodule k R) (n : ℕ) :
    f.leading V n ≤ homogeneousSubmodule (Fin 3) k n := by
  rintro _ ⟨x,_,rfl⟩
  exact f.lead_homogeneous n x

theorem leading_mono {V U : Submodule k R} (h : V ≤ U) (n : ℕ) :
    f.leading V n ≤ f.leading U n :=
  Submodule.map_mono (inf_le_inf_right _ h)

variable [CharZero k]

theorem leading_rank (V : Submodule k R) [FiniteDimensional k V] (n : ℕ) :
    Module.finrank k (f.leading V n) + Module.finrank k (orderSpace V ρ (n+1)) =
      Module.finrank k (orderSpace V ρ n) := by
  letI := finite_orderSpace V ρ n
  have eq : orderSpace V ρ n ⊓ LinearMap.ker (f.lead n) = orderSpace V ρ (n+1) := by
    refine le_antisymm (fun x h => ⟨h.1.1,(f.lead_eq_zero_iff h.1.2).mp h.2⟩) ?_
    exact fun x h => ⟨orderSpace_anti V ρ (Nat.le_succ n) h,f.lead_high n h.2⟩
  have e := rank_split (orderSpace V ρ n) (f.lead n)
  rw [eq] at e
  exact e

theorem leading_product (V U : Submodule k R) (n m : ℕ) :
    f.leading V n * f.leading U m ≤ f.leading (V*U) (n+m) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨x*y,order_mul hx hy,f.lead_mul hx.2 hy.2⟩

end Frame
end FanoThreefolds.PanelE.GenusSixRecognition
end OrderRanks

section Substitution

/-! Substitution into leading forms and the base-point-free condition. -/

universe u v w
namespace FanoThreefolds.PanelE.GenusSixRecognition
open MvPolynomial

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
variable {ρ : R →ₐ[k] k} {ι : Type w}

def FreeQuadrics (W : Submodule k (PlaneRing k)) : Prop :=
  ∀ p : Fin 3 → k, (∀ P ∈ W, aeval p P = 0) → p = 0

theorem read_linear {B : Type*} [CommRing B] [Algebra k B] (g : R →ₗ[k] B)
    (w : ι → R) {L : MvPolynomial ι k} (h : L.IsHomogeneous 1) :
    g (aeval w L) = aeval (fun i => g (w i)) L := by
  change L ∈ homogeneousSubmodule ι k 1 at h
  rw [homogeneousSubmodule_one_eq_span_X] at h
  refine Submodule.span_induction (p := fun z _ =>
    g (aeval w z) = aeval (fun i => g (w i)) z) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,rfl⟩
    rw [aeval_X,aeval_X]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add,hx,hy]
  · intro c x _ hx
    simp only [map_smul,hx]

theorem evaluate_in {n : ℕ} (w : ι → R) (M : Submodule k R) (hw : ∀ i, w i ∈ M)
    {F : MvPolynomial ι k} (h : F.IsHomogeneous n) :
    aeval w F ∈ M ^ n := by
  change F ∈ homogeneousSubmodule ι k n at h
  rw [← homogeneousSubmodule_one_pow] at h
  have hi : (homogeneousSubmodule ι k 1).map (aeval w).toLinearMap ≤ M := by
    rw [homogeneousSubmodule_one_eq_span_X,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    change aeval w (MvPolynomial.X i) ∈ M
    rw [aeval_X]
    exact hw i
  have s : aeval w F ∈ ((homogeneousSubmodule ι k 1) ^ n).map (aeval w).toLinearMap :=
    ⟨F,h,rfl⟩
  rw [Submodule.map_pow] at s
  exact (pow_le_pow_left' hi n) s

namespace Frame
variable (f : Frame ρ)

theorem lead_one_const (c : k) : f.lead 1 (algebraMap k R c) = 0 := by
  rw [f.lead_one]
  simp

variable [CharZero k]

theorem substitute (d : ℕ) (w : ι → R) (hw : ∀ i, w i ∈ RingHom.ker ρ ^ d)
    {n : ℕ} {F : MvPolynomial ι k} (h : F.IsHomogeneous n) :
    aeval w F ∈ RingHom.ker ρ ^ (d*n) ∧
      f.lead (d*n) (aeval w F) = aeval (fun i => f.lead d (w i)) F := by
  induction n generalizing F with
  | zero =>
    have hy : F ∈ (1 : Submodule k (MvPolynomial ι k)) := by
      rw [← homogeneousSubmodule_zero]
      exact h
    rw [Submodule.mem_one] at hy
    obtain ⟨c,rfl⟩ := hy
    rw [Nat.mul_zero]
    refine ⟨by simp,?_⟩
    change f.lead 0 (aeval w (C c)) = aeval (fun i => f.lead d (w i)) (C c)
    rw [f.lead_zero,aeval_C,aeval_C,ρ.commutes,Algebra.algebraMap_self_apply]
    rfl
  | succ n ih =>
    change F ∈ homogeneousSubmodule ι k (n+1) at h
    rw [← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow] at h
    rw [Nat.mul_succ]
    refine Submodule.mul_induction_on h ?_ ?_
    · intro G hg L hl
      obtain ⟨g,r⟩ := ih hg
      have l : aeval w L ∈ RingHom.ker ρ ^ d := by
        have sub := evaluate_in w ((RingHom.ker ρ ^ d : Ideal R).restrictScalars k) hw
          (show L.IsHomogeneous 1 from hl)
        rw [pow_one] at sub
        exact sub
      rw [map_mul (aeval (R := k) w),
        map_mul (aeval (R := k) (fun i => f.lead d (w i))),
        f.lead_mul g l,r,read_linear (f.lead d) w hl]
      exact ⟨by rw [pow_add]; exact Ideal.mul_mem_mul g l,rfl⟩
    · intro G H hG hH
      simp only [map_add,hG.2,hH.2, and_true]
      exact Ideal.add_mem _ hG.1 hH.1

end Frame
end FanoThreefolds.PanelE.GenusSixRecognition

end Substitution

section ProductEvaluation
open Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

theorem eval_power {ι : Type*} (k : Type u) [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (z : ι → A) (n : ℕ) :
    (homogeneousSubmodule ι k n).map (aeval z).toLinearMap =
      (Submodule.span k (Set.range z))^n := by
  rw [← homogeneousSubmodule_one_pow,Submodule.map_pow,homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span,← Set.range_comp']
  have e : (fun i => (aeval z : MvPolynomial ι k →ₐ[k] A).toLinearMap (X i)) = z := funext fun i =>
    aeval_X z i
  rw [e]

end FanoThreefolds.PanelE.GenusSixRecognition
end ProductEvaluation
