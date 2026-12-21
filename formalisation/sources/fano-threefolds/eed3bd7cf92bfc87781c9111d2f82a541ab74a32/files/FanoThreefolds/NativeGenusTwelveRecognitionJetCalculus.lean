import FanoThreefolds.NativeGenusBoundCubicProducts
import FanoThreefolds.NativeGenusBoundWedgeProduct
import FanoThreefolds.NativeGenusBoundMarkJets
import FanoThreefolds.LowGenusSmoothAffinePoint
import FanoThreefolds.NativeGenusBoundPolarForms
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.LowGenusQuadricRemainder

section SectionReadings

/-! Affine readings of sections of the complete system and its point filtration.
All spaces lie in one domain, so the division conclusions and the resulting
identities use its ordinary multiplication. -/

universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

open GenusBound.Products
abbrev PlaneRing (k : Type u) [Field k] := MvPolynomial (Fin 3) k

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

/-- The two division laws on an integral primitive hyperplane divisor. -/
structure Primitive (V : Submodule k R) : Prop where
  line : ∀ {s t a b : R}, s ∈ V → t ∈ V → s ≠ 0 → t ∉ Submodule.span k {s} →
    a ∈ V → b ∈ V → s*a = t*b → b ∈ Submodule.span k {s}
  quad : ∀ {s t a b : R}, s ∈ V → t ∈ V → s ≠ 0 → t ∉ Submodule.span k {s} →
    a ∈ V*V → b ∈ V*V → s*a = t*b → ∃ l ∈ V, b = s*l

section
variable {H B : Type*} [AddCommGroup H] [Module k H] [AddCommGroup B] [Module k B]

theorem subspace_product (a : H →ₗ[k] R) (b : B →ₗ[k] R)
    (prod : ∀ x y, ∃ z, b z = a x * a y) :
    LinearMap.range a * LinearMap.range a ≤ LinearMap.range b := by
  refine Submodule.mul_le.mpr ?_
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact prod x y

end

end FanoThreefolds.PanelE.GenusTwelveRecognition

end SectionReadings

section DifferentialFrame

/-! Three parameters at a smooth rational point and global vector fields dual at the point. -/

universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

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

end FanoThreefolds.PanelE.GenusTwelveRecognition

end DifferentialFrame

section Orders

/-! The order filtration of the affine space of hyperplane readings. -/

universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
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

/-- All numerical properties concern the given affine readings and the
actual square and powers of the maximal ideal at the chosen mark. -/
structure Orders (V : Submodule k R) (ρ : R →ₐ[k] k) : Prop where
  dim : Module.finrank k V = 14
  one : 1 ∈ V
  square : Module.finrank k (V * V) ≤ 60
  first : Module.finrank k (R ⧸ RingHom.ker ρ^2) = 4
  second : Module.finrank k (orderSpace V ρ 2) ≤ 10
  third : Module.finrank k (orderSpace V ρ 3) ≤ 4
  fourth : Module.finrank k (orderSpace V ρ 4) ≤ 0
  primitive : Primitive V

end FanoThreefolds.PanelE.GenusTwelveRecognition

end Orders


section JetSeries

/-! Leading forms in the regular affine chart.  Only the values of the
vector fields at the centre matter, so no commutation assumption is needed. -/

universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Frame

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

end FanoThreefolds.PanelE.GenusTwelveRecognition.Frame

end JetSeries

section LeadDetection

/-! The leading form recovers the class modulo the next power of the
maximal ideal. Its variables are realized by the chosen local parameters. -/

universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Frame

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

end FanoThreefolds.PanelE.GenusTwelveRecognition.Frame

end LeadDetection

section OrderRanks

/-! Ranks of the associated graded spaces of sections and products. -/

universe u v w
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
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

namespace Orders
variable {V : Submodule k R} (o : Orders V ρ)
include o

theorem finite : FiniteDimensional k V := Module.finite_of_finrank_pos (by rw [o.dim]; decide)

theorem dim_second : Module.finrank k (orderSpace V ρ 2) = 10 := by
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

theorem no_fourth {x : R} (hx : x ∈ V) (h : x ∈ RingHom.ker ρ ^ 4) : x = 0 := by
  letI := o.finite
  letI := finite_orderSpace V ρ 4
  have eq : orderSpace V ρ 4 = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero o.fourth)
  have mem : x ∈ orderSpace V ρ 4 := ⟨hx,h⟩
  rw [eq] at mem
  exact mem

end Orders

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

variable {V : Submodule k R} (o : Orders V ρ)
include o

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

theorem leading_second : f.leading V 2 = homogeneousSubmodule (Fin 3) k 2 := by
  letI := o.finite
  apply Submodule.eq_of_le_of_finrank_le (f.leading_le V 2)
  have dim : Module.finrank k (homogeneousSubmodule (Fin 3) k 2) = 6 := by
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  have eq := f.leading_rank V 2
  rw [o.dim_second] at eq
  have low : Module.finrank k (orderSpace V ρ (2+1)) ≤ 4 := o.third
  have full : 6 ≤ Module.finrank k (f.leading V 2) := by omega
  exact dim.le.trans full

include f in
theorem dim_third : Module.finrank k (orderSpace V ρ 3) = 4 := by
  letI := o.finite
  have eq := f.leading_rank V 2
  rw [o.dim_second,f.leading_second o,finrank_homogeneousSubmodule,Fintype.card_fin] at eq
  change 6 + Module.finrank k (orderSpace V ρ 3) = 10 at eq
  omega

theorem leading_third_rank : Module.finrank k (f.leading V 3) = 4 := by
  letI := o.finite
  have eq := f.leading_rank V 3
  rw [f.dim_third o] at eq
  have low : Module.finrank k (orderSpace V ρ (3+1)) ≤ 0 := o.fourth
  omega

theorem product_second :
    f.leading (V*V) 2 = homogeneousSubmodule (Fin 3) k 2 := by
  apply le_antisymm (f.leading_le _ _)
  have h := f.leading_product V V 1 1
  rw [f.leading_first o,← pow_two,homogeneousSubmodule_one_pow] at h
  exact h

include f in
theorem product_third_rank :
    Module.finrank k (orderSpace (V*V) ρ 3) ≤ 50 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  have one : (1 : R) ∈ V*V := (one_mul (1 : R)) ▸ Submodule.mul_mem_mul o.one o.one
  have sub : V ≤ V*V := fun x hx => (mul_one x) ▸ Submodule.mul_mem_mul hx o.one
  have first : f.leading (V*V) 1 = homogeneousSubmodule (Fin 3) k 1 :=
    le_antisymm (f.leading_le _ _) ((f.leading_first o).ge.trans (f.leading_mono sub 1))
  have eq₀ := order_one_rank (V*V) ρ one
  have eq₁ := f.leading_rank (V*V) 1
  have eq₂ := f.leading_rank (V*V) 2
  rw [first,finrank_homogeneousSubmodule,Fintype.card_fin] at eq₁
  rw [f.product_second o,finrank_homogeneousSubmodule,Fintype.card_fin] at eq₂
  change 3 + Module.finrank k (orderSpace (V*V) ρ 2) = _ at eq₁
  change 6 + Module.finrank k (orderSpace (V*V) ρ 3) = _ at eq₂
  have high := o.square
  omega

end Frame
end FanoThreefolds.PanelE.GenusTwelveRecognition

end OrderRanks

section Cubics
open Module MvPolynomial
open scoped Pointwise

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
noncomputable section

abbrev Forms (k : Type u) [Field k] (d : ℕ) := homogeneousSubmodule (Fin 3) k d

variable {k : Type u} [Field k]

theorem forms_rank_two (k : Type u) [Field k] : finrank k (Forms k 2) = 6 := by
  rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem forms_rank_three (k : Type u) [Field k] : finrank k (Forms k 3) = 10 := by
  rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
  decide

theorem forms_product (n m : ℕ) : Forms k n * Forms k m = Forms k (n+m) := by
  have h := pow_add (Forms k 1) n m
  simpa only [Forms,homogeneousSubmodule_one_pow] using h.symm

theorem forms_mul {n m : ℕ} {x y : PlaneRing k} (hx : x ∈ Forms k n) (hy : y ∈ Forms k m) :
    x*y ∈ Forms k (n+m) := IsHomogeneous.mul hx hy
end
end FanoThreefolds.PanelE.GenusTwelveRecognition

end Cubics

section TripleProducts
open Module
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open GenusBound.Products

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {R : Type v} [CommRing R] [IsDomain R] [Algebra k R]

noncomputable def multiplyInto (V : Submodule k R) : V →ₗ[k] V →ₗ[k] (V*V : Submodule k R) :=
  LinearMap.mk₂ k (fun (x y : V) =>
    (⟨x.val*y.val,Submodule.mul_mem_mul x.property y.property⟩ : (V*V : Submodule k R)))
    (fun x y z => Subtype.ext (add_mul x.val y.val z.val))
    (fun c x y => Subtype.ext (smul_mul_assoc c x.val y.val))
    (fun x y z => Subtype.ext (mul_add x.val y.val z.val))
    (fun c x y => Subtype.ext (mul_smul_comm c x.val y.val))

def Exchanges (V : Submodule k R) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, a ≠ 0 → a*b = c*d →
    c ∈ Submodule.span k {a} ∨ d ∈ Submodule.span k {a}

theorem exchange_rank (V : Submodule k R) [FiniteDimensional k V]
    (swap : Exchanges V) (high : 4 ≤ finrank k V) :
    4 * finrank k V - 6 ≤ finrank k (V*V : Submodule k R) := by
  letI := finite_product (V := V) (U := V)
  have sym (x y : V) : multiplyInto V x y = multiplyInto V y x := Subtype.ext (mul_comm _ _)
  refine product_rank (multiplyInto V) sym (product_identity _ sym ?_ ?_) high
  · intro a ne x y h
    have nz : a.val ≠ 0 := fun e => ne (Subtype.ext e)
    exact Subtype.ext (mul_left_cancel₀ nz (congrArg Subtype.val h))
  · intro a b c d h e
    have lift (z : V) (hz : z.val ∈ Submodule.span k {a.val}) :
        z ∈ Submodule.span k {a} := by
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hz
      exact Submodule.mem_span_singleton.mpr ⟨r,Subtype.ext hr⟩
    exact Or.imp (lift c) (lift d) (swap _ a.property _ b.property _ c.property _ d.property
      (fun z => h (Subtype.ext z)) (congrArg Subtype.val e))

theorem Primitive.exchanges {V U : Submodule k R} (prim : Primitive V) (sub : U ≤ V) :
    Exchanges U := by
  intro a ha b hb c hc d hd ne eq
  exact or_iff_not_imp_left.mpr (fun out => prim.line (sub ha) (sub hc) ne out (sub hb) (sub hd) eq)

end FanoThreefolds.PanelE.GenusTwelveRecognition
end TripleProducts

section JetProducts
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

open MvPolynomial Module
variable {k : Type u} [Field k] [CharZero k] {R : Type v} [CommRing R] [Algebra k R]
  {ρ : R →ₐ[k] k} {V U : Submodule k R}

theorem order_product (V U : Submodule k R) (ρ : R →ₐ[k] k) (n m : ℕ) :
    orderSpace V ρ n * orderSpace U ρ m ≤ orderSpace (V*U) ρ (n+m) :=
  Submodule.mul_le.mpr (fun _ hx _ hy => order_mul hx hy)

namespace Frame

variable (f : Frame ρ)

theorem leading_exact_product (V U : Submodule k R) (n m : ℕ) :
    (orderSpace V ρ n * orderSpace U ρ m).map (f.lead (n+m)) =
      f.leading V n * f.leading U m := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [f.lead_mul ha.2 hb.2]
      exact Submodule.mul_mem_mul ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,f.lead_mul hx.2 hy.2⟩


variable (o : Orders V ρ)
include o

theorem full_cubic : f.leading (V*V) 3 = Forms k 3 := by
  have sub := f.leading_product V V 1 2
  rw [f.leading_first o,f.leading_second o] at sub
  exact le_antisymm (f.leading_le _ _) ((forms_product (k := k) 1 2).ge.trans sub)

theorem full_quartic : f.leading (V*V) 4 = Forms k 4 := by
  have sub := f.leading_product V V 2 2
  rw [f.leading_second o] at sub
  exact le_antisymm (f.leading_le _ _) ((forms_product (k := k) 2 2).ge.trans sub)

include f in
theorem fifth_bound : finrank k (orderSpace (V*V) ρ 5) ≤ 25 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  have e := f.leading_rank (V*V) 3
  have d := f.leading_rank (V*V) 4
  have q : finrank k (Forms k 4) = 15 := by
    rw [Forms,finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  rw [f.full_cubic o,forms_rank_three] at e
  rw [f.full_quartic o,q] at d
  have h := f.product_third_rank o
  have d4 : finrank k (orderSpace (V*V) ρ 4) ≤ 40 :=
    Nat.le_of_add_le_add_left (show 10 + finrank k (orderSpace (V*V) ρ 4) ≤ 10 + 40
      from e.le.trans h)
  exact Nat.le_of_add_le_add_left
    (show 15 + finrank k (orderSpace (V*V) ρ 5) ≤ 15 + 25 from d.le.trans d4)

variable [IsAlgClosed k] [IsDomain R]

include f in
theorem square_lower :
    10 ≤ finrank k (orderSpace V ρ 3 * orderSpace V ρ 3 : Submodule k R) := by
  letI := o.finite
  letI := finite_orderSpace V ρ 3
  have r := f.dim_third o
  have h := exchange_rank (orderSpace V ρ 3)
    (o.primitive.exchanges (orderSpace_le V ρ 3)) r.ge
  rw [r] at h
  exact h

theorem quintic_bound :
    finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)) ≤ 15 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  letI := finite_orderSpace (V*V) ρ 5
  letI := finite_orderSpace (V*V) ρ 6
  letI : FiniteDimensional k (f.leading (V*V) 5) :=
    Submodule.finiteDimensional_of_le (f.leading_le (V*V) 5)
  have sub := f.leading_product V V 2 3
  rw [f.leading_second o] at sub
  have a : finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)) ≤
      finrank k (f.leading (V*V) 5) := Submodule.finrank_mono sub
  have b : 10 ≤ finrank k (orderSpace (V*V) ρ 6) :=
    (f.square_lower o).trans (Submodule.finrank_mono (order_product V V ρ 3 3))
  have eq := f.leading_rank (V*V) 5
  exact Nat.le_of_add_le_add_right
    (show finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k)) + 10 ≤ 15 + 10
      from (Nat.add_le_add a b).trans (eq.le.trans (f.fifth_bound o)))

/-- Once the quintic products have the expected rank, every sixth-order
product of sections is a combination of products of two triple sections. -/
theorem sixth_products (low : 15 ≤ finrank k (Forms k 2 * f.leading V 3 : Submodule k (PlaneRing k))) :
    orderSpace V ρ 3 * orderSpace V ρ 3 = orderSpace (V*V) ρ 6 := by
  letI := o.finite
  letI := finite_product (V := V) (U := V)
  letI := finite_orderSpace (V*V) ρ 5
  letI := finite_orderSpace (V*V) ρ 6
  letI : FiniteDimensional k (f.leading (V*V) 5) :=
    Submodule.finiteDimensional_of_le (f.leading_le (V*V) 5)
  have sub := f.leading_product V V 2 3
  rw [f.leading_second o] at sub
  have a : 15 ≤ finrank k (f.leading (V*V) 5) := low.trans (Submodule.finrank_mono sub)
  have eq := f.leading_rank (V*V) 5
  have upper : finrank k (orderSpace (V*V) ρ 6) ≤ 10 :=
    Nat.le_of_add_le_add_left
      (show 15 + finrank k (orderSpace (V*V) ρ 6) ≤ 15 + 10 from
        (Nat.add_le_add a le_rfl).trans (eq.le.trans (f.fifth_bound o)))
  exact Submodule.eq_of_le_of_finrank_le (order_product V V ρ 3 3)
    (upper.trans (f.square_lower o))

end Frame
end FanoThreefolds.PanelE.GenusTwelveRecognition
end JetProducts
