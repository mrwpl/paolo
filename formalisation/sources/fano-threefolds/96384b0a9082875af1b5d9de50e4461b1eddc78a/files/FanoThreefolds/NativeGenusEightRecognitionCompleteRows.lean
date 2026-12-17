import FanoThreefolds.NativeGenusEightRecognitionBasisTests
import FanoThreefolds.NativeGenusEightRecognitionPluckerValues

open Matrix Module

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian

open API20261208.GenusEight

variable {k : Type u} [Field k]
    {P : Type u} [AddCommGroup P] [Module k P]
    {Z : Type u} [AddCommGroup Z] [Module k Z]
    {U : Type u} [AddCommGroup U] [Module k U]
    {V : Type u} [AddCommGroup V] [Module k V]
    {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]

def Division (μ : P →ₗ[k] P →ₗ[k] Z) : Prop :=
  ∀ a b c r t m u v n, a ≠ 0 → b ∉ Submodule.span k {a} →
    μ c r - μ b t + μ a m = 0 → μ c u - μ b v + μ a n = 0 →
    ∃ z, μ z a = μ r v - μ u t

private theorem pivot (μ : P →ₗ[k] P →ₗ[k] Z) (div : Division μ)
    (F : P →ₗ[k] R) (G : Z →ₗ[k] R) (inj : Function.Injective G)
    (mul : ∀ a b, G (μ a b) = F a * F b)
    (y : Fin 6 → P) (ind : LinearIndependent k y)
    (r s : Fin 4 → P) (hr : front (F ∘ y) (F ∘ r) = 0)
    (hs : front (F ∘ y) (F ∘ s) = 0) :
    ∃ z, μ z (y 0) = μ (r 0) (s 1) - μ (s 0) (r 1) := by
  have outside : y 1 ∉ Submodule.span k {y 0} := by
    obtain ⟨l,hl⟩ := basis_tests ind ![0,1,0,0,0,0]
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have e := congrArg l hc
    simp [hl] at e
  have step (t : Fin 4 → P) (eq : front (F ∘ y) (F ∘ t) = 0) :
      μ (y 3) (t 0) - μ (y 1) (t 1) + μ (y 0) (t 2) = 0 := by
    apply inj
    rw [map_add,map_sub,mul,mul,mul,map_zero, mul_comm (F (y 3)),mul_comm (F (y 1)),
      mul_comm (F (y 0))]
    exact congrFun eq 0
  exact div (y 0) (y 1) (y 3) (r 0) (r 1) (r 2) (s 0) (s 1) (s 2)
    (ind.ne_zero _) outside (step _ hr) (step _ hs)

set_option maxHeartbeats 680000 in
theorem complete_rows (μ : P →ₗ[k] P →ₗ[k] Z) (div : Division μ)
    (F : P →ₗ[k] R) (G : Z →ₗ[k] R) (iF : Function.Injective F) (inj : Function.Injective G)
    (mul : ∀ a b, G (μ a b) = F a * F b)
    (I : V →ₗ[k] U) (J : U →ₗ[k] P) (ii : Function.Injective I) (ij : Function.Injective J)
    (L : U →ₗ[k] A) (li : ∀ v, L (I v) = 0)
    (top : ∀ a b c d e f, μ (J a) (J b) = μ (J c) (J d) - μ (J e) (J f) →
      L a * L b = L c * L d - L e * L f)
    (y : Fin 6 → V) (t : Fin 3 → U)
    (iy : LinearIndependent k y) (it : LinearIndependent k (L ∘ t))
    (l n : Fin 4 → V)
    (q : pf (F ∘ J ∘ I ∘ y) = 0)
    (hr : front (F ∘ J ∘ I ∘ y) (F ∘ J ∘ (first t - I ∘ l)) = 0)
    (hs : front (F ∘ J ∘ I ∘ y) (F ∘ J ∘ (second t - I ∘ n)) = 0) :
    ∃ b : Fin 15 → P, Tests k b ∧ ∀ i, TestSlice.quadValues (F ∘ b) i = 0 := by
  let r := first t - I ∘ l
  let s := second t - I ∘ n
  let w := J ∘ I ∘ y
  have iw : LinearIndependent k w :=
    (iy.map' I (LinearMap.ker_eq_bot.mpr ii)).map' J (LinearMap.ker_eq_bot.mpr ij)
  obtain ⟨z,hz⟩ := pivot μ div F G inj mul w iw (J ∘ r) (J ∘ s) hr hs
  have off : z ∉ LinearMap.range J := by
    rintro ⟨a,e⟩
    rw [← e] at hz
    have bad := top a (I (y 0)) (r 0) (s 1) (s 0) (r 1) hz
    have nt : L (t 0) ≠ 0 := it.ne_zero 0
    change L a * L (I (y 0)) =
      L (t 0 - I (l 0)) * L (t 0 - I (n 1)) -
      L (0 - I (n 0)) * L (t 1 - I (l 1)) at bad
    simp only [map_sub,li,sub_zero,map_zero,mul_zero,zero_mul] at bad
    exact mul_ne_zero nt nt bad.symm
  refine ⟨pack z (J ∘ r) (J ∘ s) w,tests_from_jets I J ii ij L li y iy t it z off l n,?_⟩
  have val := congrArg G hz
  rw [map_sub,mul,mul,mul] at val
  have eq : F z * F (w 0) - F (J (r 0)) * F (J (s 1)) +
      F (J (r 1)) * F (J (s 0)) = 0 := by
    rw [val]
    simp only [Function.comp_apply]
    ring
  have nz : F (w 0) ≠ 0 := (map_ne_zero_iff F iF).mpr (iw.ne_zero 0)
  have map : F ∘ pack z (J ∘ r) (J ∘ s) w =
      pack (F z) (F ∘ J ∘ r) (F ∘ J ∘ s) (F ∘ w) :=
    pack_map z (J ∘ r) (J ∘ s) w F
  rw [map]
  exact plucker_values (F z) _ _ _ nz q hr hs eq

end FanoThreefolds.PanelE.GenusEightRecognition.Pfaffian
