import FanoThreefolds.NativeGenusBoundCubicProducts

/-! Affine readings of sections of the complete system and its point filtration.
All spaces lie in one domain, so the division conclusions and the resulting
identities use its ordinary multiplication. -/

universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition

open GenusBound.Products
abbrev PlaneRing (k : Type u) [Field k] := MvPolynomial (Fin 3) k

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]

/-- The two division laws on an integral primitive hyperplane divisor. -/
structure Primitive (V : Submodule k R) : Prop where
  line : ∀ {s t a b : R}, s ∈ V → t ∈ V → s ≠ 0 → t ∉ Submodule.span k {s} →
    a ∈ V → b ∈ V → s*a = t*b → b ∈ Submodule.span k {s}
  quad : ∀ {s t a b : R}, s ∈ V → t ∈ V → s ≠ 0 → t ∉ Submodule.span k {s} →
    a ∈ V*V → b ∈ V*V → s*a = t*b → ∃ l ∈ V, b = s*l

/-- Values and first two leading orders at the chosen smooth rational point.
The comparison maps on products are only specified on the indicated spaces. -/
structure Jets (V : Submodule k R) where
  T : Submodule k R
  U : Submodule k R
  UT : U ≤ T
  TV : T ≤ V
  rankV : Module.finrank k V = 12
  rankU : Module.finrank k U = 8
  square : Module.finrank k (U*U : Submodule k R) ≤ 30
  r0 : R →ₗ[k] PlaneRing k
  r1 : R →ₗ[k] PlaneRing k
  r2 : R →ₗ[k] PlaneRing k
  ker0 : ∀ {x}, x ∈ V → (r0 x = 0 ↔ x ∈ T)
  ker1 : ∀ {x}, x ∈ T → (r1 x = 0 ↔ x ∈ U)
  lin : ∀ {x}, x ∈ T → r1 x ∈ PlaneForms k 1
  quad : ∀ {x}, x ∈ U → r2 x ∈ PlaneForms k 2
  onto : ∀ y ∈ PlaneForms k 2, ∃ x ∈ U, r2 x = y
  read0 : R →ₗ[k] PlaneRing k
  read1 : R →ₗ[k] PlaneRing k
  read2 : R →ₗ[k] PlaneRing k
  mul0 : ∀ {x y}, x ∈ U → y ∈ V → read0 (x*y) = r2 x * r0 y
  mul1 : ∀ {x y}, x ∈ U → y ∈ T → read1 (x*y) = r2 x * r1 y
  mul2 : ∀ {x y}, x ∈ U → y ∈ U → read2 (x*y) = r2 x * r2 y
  readVV : R →ₗ[k] PlaneRing k
  readTT : R →ₗ[k] PlaneRing k
  mulVV : ∀ {x y}, x ∈ V → y ∈ V → readVV (x*y) = r0 x * r0 y
  mulTT : ∀ {x y}, x ∈ T → y ∈ T → readTT (x*y) = r1 x * r1 y

namespace Jets

variable {V : Submodule k R} (J : Jets V)

theorem UV : J.U ≤ V := J.UT.trans J.TV

include J in
theorem finiteV : Module.Finite k V := Module.finite_of_finrank_pos (by
  rw [J.rankV]; decide)

theorem finiteU : Module.Finite k J.U := Module.finite_of_finrank_pos (by
  rw [J.rankU]; decide)

theorem zero0 {x : R} (h : x ∈ J.T) : J.r0 x = 0 := (J.ker0 (J.TV h)).mpr h
theorem zero1 {x : R} (h : x ∈ J.U) : J.r1 x = 0 := (J.ker1 (J.UT h)).mpr h

end Jets

section Maps

variable {H M N B : Type*} [AddCommGroup H] [Module k H] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup B] [Module k B]

private theorem extend {E : Type*} [AddCommGroup E] [Module k E]
    (a : E →ₗ[k] R) (ia : Function.Injective a) {d : ℕ} (f : E →ₗ[k] PlaneForms k d) :
    ∃ g : R →ₗ[k] PlaneRing k, ∀ x, g (a x) = (f x).val := by
  obtain ⟨b,h⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ia)
  let e := (PlaneForms k d).subtype.comp f
  exact ⟨e.comp b, fun x => congrArg e (LinearMap.congr_fun h x)⟩

private theorem kernel_range {E F : Type*} [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F] (a : E →ₗ[k] R) (ia : Function.Injective a)
    (b : F →ₗ[k] E) {d : ℕ} (f : E →ₗ[k] PlaneForms k d)
    (g : R →ₗ[k] PlaneRing k) (eval : ∀ x, g (a x) = (f x).val)
    (ker : ∀ x, f x = 0 ↔ ∃ y, b y = x) {x} (hx : x ∈ LinearMap.range a) :
    g x = 0 ↔ x ∈ LinearMap.range (a.comp b) := by
  obtain ⟨x,rfl⟩ := hx
  rw [eval,show (f x).val = 0 ↔ f x = 0 from
    ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩,ker]
  exact ⟨fun ⟨y,eq⟩ => ⟨y,congrArg a eq⟩,fun ⟨y,eq⟩ => ⟨y,ia eq⟩⟩

theorem subspace_product (a : H →ₗ[k] R) (b : B →ₗ[k] R)
    (prod : ∀ x y, ∃ z, b z = a x * a y) :
    LinearMap.range a * LinearMap.range a ≤ LinearMap.range b := by
  refine Submodule.mul_le.mpr ?_
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact prod x y

set_option maxHeartbeats 550000 in
theorem jets_of_maps (A : H →ₗ[k] R) (ia : Function.Injective A)
    (I : M →ₗ[k] N) (ii : Function.Injective I)
    (J : N →ₗ[k] H) (ij : Function.Injective J)
    (B₂ : B →ₗ[k] R)
    (dimH : Module.finrank k H = 12) (dimM : Module.finrank k M = 8)
    (dimB : Module.finrank k B = 30)
    (prod : ∀ x y, ∃ z, B₂ z = A (J (I x)) * A (J (I y)))
    (f₀ : H →ₗ[k] PlaneForms k 0)
    (f₁ : N →ₗ[k] PlaneForms k 1)
    (f₂ : M →ₗ[k] PlaneForms k 2)
    (step₀ : ∀ x, f₀ x = 0 ↔ ∃ y, J y = x)
    (step₁ : ∀ x, f₁ x = 0 ↔ ∃ y, I y = x)
    (onto : Function.Surjective f₂)
    (S₀ S₁ S₂ : R →ₗ[k] PlaneRing k)
    (c₀ : ∀ x y, S₀ (A (J (I x))*A y) = (f₂ x).val * (f₀ y).val)
    (c₁ : ∀ x y, S₁ (A (J (I x))*A (J y)) = (f₂ x).val * (f₁ y).val)
    (c₂ : ∀ x y, S₂ (A (J (I x))*A (J (I y))) = (f₂ x).val * (f₂ y).val)
    (SV ST : R →ₗ[k] PlaneRing k)
    (cv : ∀ x y, SV (A x * A y) = (f₀ x).val * (f₀ y).val)
    (ct : ∀ x y, ST (A (J x) * A (J y)) = (f₁ x).val * (f₁ y).val) :
    Nonempty (Jets (LinearMap.range A)) := by
  let C := A.comp J
  let D := C.comp I
  have ic : Function.Injective C := ia.comp ij
  have id' : Function.Injective D := ic.comp ii
  letI : Module.Finite k B := Module.finite_of_finrank_pos (by rw [dimB]; decide)
  have inc := subspace_product D B₂ prod
  obtain ⟨r₀,h₀⟩ := extend A ia f₀
  obtain ⟨r₁,h₁⟩ := extend C ic f₁
  obtain ⟨r₂,h₂⟩ := extend D id' f₂
  refine ⟨⟨LinearMap.range C,LinearMap.range D,
    fun _ ⟨x,hx⟩ => ⟨I x,hx⟩,fun _ ⟨x,hx⟩ => ⟨J x,hx⟩,
    (LinearMap.finrank_range_of_inj ia).trans dimH,
    (LinearMap.finrank_range_of_inj id').trans dimM,
    (Submodule.finrank_mono inc).trans (B₂.finrank_range_le.trans_eq dimB),
    r₀,r₁,r₂,kernel_range A ia J f₀ r₀ h₀ step₀,kernel_range C ic I f₁ r₁ h₁ step₁,
    ?_,?_,?_,S₀,S₁,S₂,?_,?_,?_,SV,ST,?_,?_⟩⟩
  · rintro _ ⟨x,rfl⟩
    rw [h₁]
    exact (f₁ x).property
  · rintro _ ⟨x,rfl⟩
    rw [h₂]
    exact (f₂ x).property
  · intro y hy
    obtain ⟨x,hx⟩ := onto ⟨y,hy⟩
    exact ⟨D x, ⟨x,rfl⟩, (h₂ x).trans (congrArg Subtype.val hx)⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [h₂,h₀]
    exact c₀ x y
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [h₂,h₁]
    exact c₁ x y
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [h₂,h₂]
    exact c₂ x y
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [h₀,h₀]
    exact cv x y
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    rw [h₁,h₁]
    exact ct x y

end Maps

end FanoThreefolds.PanelE.GenusTenRecognition
