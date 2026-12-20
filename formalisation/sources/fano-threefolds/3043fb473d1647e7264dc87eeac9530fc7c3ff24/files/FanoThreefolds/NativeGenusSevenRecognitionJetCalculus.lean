import FanoThreefolds.NativeGenusSevenRecognitionDifferentialOrders
import FanoThreefolds.NativeGenusBoundPolarForms
import FanoThreefolds.PanelBLinearSubstitution

section JetSeries

/-! Leading forms in the regular affine chart.  Only the values of the
vector fields at the centre matter, so no commutation assumption is needed. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Frame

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

theorem double_iff (f : Frame ρ) (x : R) :
    Polar.Double ρ x ↔ x ∈ RingHom.ker ρ ^ 2 := by
  constructor
  · exact fun h => f.detect x h.1 (fun i => h.2 (f.D i))
  · intro h
    refine ⟨RingHom.mem_ker.mp (Ideal.pow_le_self (by decide : 2 ≠ 0) h),fun D => ?_⟩
    have t := lowers D 1 h
    rw [pow_one] at t
    exact t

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

end FanoThreefolds.PanelE.GenusSevenRecognition.Frame

end JetSeries

section LeadDetection

/-! The leading form recovers the class modulo the next power of the
maximal ideal. Its variables are realized by the chosen local parameters. -/

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Frame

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

end FanoThreefolds.PanelE.GenusSevenRecognition.Frame

end LeadDetection

section OrderRanks

/-! Ranks of the associated graded spaces of sections and products. -/

universe u v w
namespace FanoThreefolds.PanelE.GenusSevenRecognition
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

theorem dim_second : Module.finrank k (orderSpace V ρ 2) = 5 := by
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

theorem leading_second_rank :
    Module.finrank k (f.leading V 2) = 4 ∨ Module.finrank k (f.leading V 2) = 5 := by
  letI := o.finite
  have eq := f.leading_rank V 2
  rw [o.dim_second] at eq
  have low : Module.finrank k (orderSpace V ρ (2+1)) ≤ 1 := o.third
  omega

theorem product_second :
    f.leading (V*V) 2 = homogeneousSubmodule (Fin 3) k 2 := by
  apply le_antisymm (f.leading_le _ _)
  have h := f.leading_product V V 1 1
  rw [f.leading_first o,← pow_two,homogeneousSubmodule_one_pow] at h
  exact h

include f in
theorem product_third_rank :
    Module.finrank k (orderSpace (V*V) ρ 3) ≤ 25 := by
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
end FanoThreefolds.PanelE.GenusSevenRecognition

end OrderRanks

section Substitution

/-! Substitution into leading forms and the base-point-free condition. -/

universe u v w
namespace FanoThreefolds.PanelE.GenusSevenRecognition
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
end FanoThreefolds.PanelE.GenusSevenRecognition

end Substitution

section BasePoint

/-! Base points of the second jets would give actual tangent lines
contained in every chosen quadric. -/

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (One)

universe u v
namespace FanoThreefolds.PanelE.GenusSevenRecognition.Frame

open GenusBound.Projection
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : Type v}
    [CommRing R] [IsDomain R] [Algebra k R] {ρ : R →ₐ[k] k}

private theorem polar_test (f : Frame ρ)
    (L : One k 8 →ₗ[k] R) (w : Fin 9 → R) (acts : ∀ x, L x = aeval w x.val)
    (p : Fin 3 → k) (base : ∀ P ∈ f.leading (LinearMap.range L) 2, aeval p P = 0)
    (F : polyGrading k 8 2) (zero : aeval w F.val = 0) :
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
    (L : One k 8 →ₗ[k] R) (w : Fin 9 → R) (acts : ∀ x, L x = aeval w x.val)
    (o : Orders (LinearMap.range L) ρ) (a : Fin 9) (one : w a = 1)
    (F : Fin 10 → polyGrading k 8 2) (van : ∀ i, aeval w (F i).val = 0)
    (avoid : ∀ b : Fin 9 → k, b a = 0 → (∀ i, aeval b (F i).val = 0) →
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
    rw [f.leading_first o]
    exact isHomogeneous_X k i
  obtain ⟨x,hx,ex⟩ := mem
  obtain ⟨T,rfl⟩ := hx.1
  rw [acts,read_linear _ _ T.property] at ex
  have hit : aeval b T.val = p i :=
    (comp_aeval_apply (fun j => f.lead 1 (w j)) (aeval p) T.val).symm.trans
      ((congrArg (aeval p) ex).trans (aeval_X p i))
  rw [z] at hit
  exact hit.symm.trans (by
    have h := evaluate_in (fun _ : Fin 9 => (0 : k)) (⊥ : Submodule k k)
      (fun _ => Submodule.zero_mem _) T.property
    rw [pow_one] at h
    exact h)

end FanoThreefolds.PanelE.GenusSevenRecognition.Frame

end BasePoint

section ProductEvaluation

/-! Homogeneous independence and multiplication in a five-dimensional system. -/

open Module MvPolynomial
universe u v w
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

def NoRelation (k : Type u) [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (z : Fin 5 → A) (n : ℕ) : Prop :=
  ∀ F : homogeneousSubmodule (Fin 5) k n, aeval z F.val = 0 → F.val = 0

theorem eval_power {ι : Type*} (k : Type u) [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (z : ι → A) (n : ℕ) :
    (homogeneousSubmodule ι k n).map (aeval z).toLinearMap =
      (Submodule.span k (Set.range z))^n := by
  rw [← homogeneousSubmodule_one_pow,Submodule.map_pow,homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span,← Set.range_comp']
  have e : (fun i => (aeval z : MvPolynomial ι k →ₐ[k] A).toLinearMap (X i)) = z := funext fun i =>
    aeval_X z i
  rw [e]

theorem no_relation_iff {U : Submodule k R} {z : Fin 5 → R}
    (gen : Submodule.span k (Set.range z) = U) (n : ℕ) :
    NoRelation k z n ↔ finrank k (homogeneousSubmodule (Fin 5) k n) ≤
      finrank k (U^n : Submodule k R) := by
  let H := homogeneousSubmodule (Fin 5) k n
  let e : MvPolynomial (Fin 5) k →ₗ[k] R := (aeval z).toLinearMap
  let K := H ⊓ LinearMap.ker e
  letI : FiniteDimensional k K := Submodule.finiteDimensional_of_le
    (show K ≤ H from inf_le_left)
  have r : finrank k (U^n : Submodule k R) + finrank k K = finrank k H := by
    rw [← gen,← eval_power]
    exact rank_split H e
  constructor
  · intro h
    have bot : K = ⊥ := bot_unique fun x hx => show x = 0 from h ⟨x,hx.1⟩ hx.2
    rw [bot,finrank_bot,add_zero] at r
    exact r.ge
  · intro h F vanish
    change finrank k H ≤ _ at h
    have bot : K = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have mem : F.val ∈ K := ⟨F.property,vanish⟩
    exact (show F.val ∈ (⊥ : Submodule k (MvPolynomial (Fin 5) k)) from bot.le mem)

theorem eval_scale {ι : Type*} (z : ι → R) (c : R) (n : ℕ)
    {F : MvPolynomial ι k} (hF : F ∈ homogeneousSubmodule ι k (n+1)) :
    aeval (fun i => z i * c) F = aeval z F * c^(n+1) := by
  have one {G : MvPolynomial ι k} (hG : G ∈ homogeneousSubmodule ι k 1) :
      aeval (fun i => z i * c) G = aeval z G * c := by
    rw [homogeneousSubmodule_one_eq_span_X] at hG
    refine Submodule.span_induction (p := fun G _ =>
      aeval (fun i => z i * c) G = aeval z G * c) ?_ ?_ ?_ ?_ hG
    · rintro _ ⟨i,rfl⟩
      rw [aeval_X,aeval_X]
    · rw [map_zero,map_zero,zero_mul]
    · intro a b _ _ ea eb
      rw [map_add,map_add,ea,eb,add_mul]
    · intro a b _ e
      rw [map_smul,map_smul,e,smul_mul_assoc]
  induction n generalizing F with
  | zero => rw [one hF,pow_one]
  | succ n ih =>
    have prod : F ∈ homogeneousSubmodule ι k (n+1) * homogeneousSubmodule ι k 1 := by
      rw [← homogeneousSubmodule_one_pow (σ := ι) k (n+1),← pow_succ,
        homogeneousSubmodule_one_pow]
      exact hF
    refine Submodule.mul_induction_on prod ?_ ?_
    · intro a ha b hb
      rw [map_mul (aeval (R := k) (fun i => z i * c)),map_mul (aeval (R := k) z),
        ih ha,one hb,pow_succ c (n+1)]
      ring
    · intro a b ea eb
      rw [map_add,map_add,ea,eb,add_mul]

theorem matching_zero {S : Type*} [CommRing S] [Algebra k S]
    {A : Type w} [CommRing A] [IsDomain A] [Algebra k A]
    {ι : Type*} {z : ι → R} {y : ι → S}
    (φ : R →ₐ[k] A) (ψ : S →ₐ[k] A) (iφ : Function.Injective φ) (iψ : Function.Injective ψ)
    {c : A} (nc : c ≠ 0) (e : ∀ i, ψ (y i) * c = φ (z i))
    (n : ℕ) {F : MvPolynomial ι k} (hF : F ∈ homogeneousSubmodule ι k (n+1)) :
    aeval z F = 0 ↔ aeval y F = 0 := by
  rw [← iφ.eq_iff,← iψ.eq_iff,map_zero,map_zero,comp_aeval_apply,comp_aeval_apply]
  have eq : (fun i => φ (z i)) = fun i => ψ (y i) * c := funext fun i => (e i).symm
  rw [eq,eval_scale _ _ n hF,mul_eq_zero]
  exact or_iff_left (pow_ne_zero _ nc)

end FanoThreefolds.PanelE.GenusSevenRecognition

end ProductEvaluation
