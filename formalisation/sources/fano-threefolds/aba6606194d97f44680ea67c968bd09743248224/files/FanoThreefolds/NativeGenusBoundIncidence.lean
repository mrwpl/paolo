import FanoThreefolds.NativeGenusBoundElimination
import FanoThreefolds.LowGenusSmoothAffinePoint

/-! A dominant affine incidence family has a rational member at which
all infinitesimal motions of the mark lift. The incidence equations can
include auxiliary coordinates imposing open conditions. -/

universe u
namespace FanoThreefolds.PanelE.GenusBound.Incidence

open GenericLine

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    {B : Type u} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- The motions lift while preserving all the chosen incidence equations. -/
def Lifts (I : Ideal B) (ψ : B →ₐ[k] k) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra k C] (π : C →ₐ[k] k),
    IsNilpotent (RingHom.ker π) → ∀ α : A →ₐ[k] C,
    (∀ a, π (α a) = ψ (algebraMap A B a)) →
    ∃ ν : B →ₐ[k] C, (∀ b, π (ν b) = ψ b) ∧
      (∀ a, ν (algebraMap A B a) = α a) ∧ ∀ b ∈ I, ν b = 0

private theorem smooth_lifts {D : Type u} [CommRing D] [Algebra k D] [Algebra A D]
    [IsScalarTower k A D] [Algebra.FormallySmooth A D]
    (ψ : D →ₐ[k] k) (C : Type u) [CommRing C] [Algebra k C] (π : C →ₐ[k] k)
    (nil : IsNilpotent (RingHom.ker π)) (α : A →ₐ[k] C)
    (tri : ∀ a, π (α a) = ψ (algebraMap A D a)) :
    ∃ ν : D →ₐ[k] C, (∀ b, π (ν b) = ψ b) ∧ (∀ a, ν (algebraMap A D a) = α a) := by
  letI : Algebra A C := α.toRingHom.toAlgebra
  letI : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq (fun r => (α.commutes r).symm)
  let J : Ideal C := RingHom.ker π
  let e : D →ₐ[k] C ⧸ J := (Algebra.ofId k (C ⧸ J)).comp ψ
  have comm (a : A) : e (algebraMap A D a) = algebraMap A (C ⧸ J) a := by
    change algebraMap k (C ⧸ J) (ψ (algebraMap A D a)) = _
    rw [IsScalarTower.algebraMap_apply k C (C ⧸ J),IsScalarTower.algebraMap_apply A C (C ⧸ J)]
    apply Ideal.Quotient.eq.mpr
    change π (algebraMap k C (ψ (algebraMap A D a)) - α a) = 0
    rw [map_sub,π.commutes,tri]
    exact sub_self _
  let g : D →ₐ[A] C ⧸ J := { e.toRingHom with commutes' := comm }
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_lift J nil g
  refine ⟨f.restrictScalars k,fun b => ?_,fun a => f.commutes a⟩
  have eq : algebraMap C (C ⧸ J) (f b) = algebraMap k (C ⧸ J) (ψ b) :=
    DFunLike.congr_fun hf b
  rw [IsScalarTower.algebraMap_apply k C (C ⧸ J)] at eq
  have z : π (f b - algebraMap k C (ψ b)) = 0 := Ideal.Quotient.eq.mp eq
  rw [map_sub,π.commutes] at z
  exact sub_eq_zero.mp z

private theorem lift_through_smooth {D : Type u} [CommRing D] [Algebra k D] [Algebra A D]
    [IsScalarTower k A D] [Algebra.FormallySmooth A D]
    (I : Ideal B) (φ : B →ₐ[A] D) (kills : ∀ b ∈ I, φ b = 0) (ρ : D →ₐ[k] k) :
    Lifts k A I (ρ.comp (φ.restrictScalars k)) := by
  intro C _ _ π nil α tri
  have comp (a) : π (α a) = ρ (algebraMap A D a) :=
    (tri a).trans (congrArg ρ (φ.commutes a))
  obtain ⟨ν,spec,mark⟩ := smooth_lifts k A ρ C π nil α comp
  exact ⟨ν.comp (φ.restrictScalars k),fun b => spec (φ b),
    fun a => (congrArg ν (φ.commutes a)).trans (mark a),
    fun b hb => (congrArg ν (kills b hb)).trans (map_zero _)⟩

variable [IsDomain A] [IsAlgClosed k] [Algebra.FiniteType k A]

/-- A component dominating the chart exists by evaluation on its principal open. -/
private theorem dominant_prime (I : Ideal B) (h : A) (nh : h ≠ 0)
    (hits : ∀ ρ : A →ₐ[k] k, ρ h ≠ 0 → ∃ ψ : B →ₐ[k] k,
      (∀ a, ψ (algebraMap A B a) = ρ a) ∧ ∀ b ∈ I, ψ b = 0) :
    ∃ q : Ideal B, q.IsPrime ∧ I ≤ q ∧ Function.Injective (algebraMap A (B ⧸ q)) := by
  let S := (nonZeroDivisors A).map (algebraMap A B).toMonoidHom
  have dis : Disjoint (I : Set B) S := by
    apply Set.disjoint_left.mpr
    rintro _ hb ⟨a,ha,rfl⟩
    obtain ⟨ρ,avoid⟩ := rational_away k (h * a) (mul_ne_zero nh (nonZeroDivisors.ne_zero ha))
    rw [map_mul] at avoid
    obtain ⟨ψ,tri,kill⟩ := hits ρ (left_ne_zero_of_mul avoid)
    exact right_ne_zero_of_mul avoid ((tri a).symm.trans (kill _ hb))
  obtain ⟨q,hq,inc,hd⟩ := Ideal.exists_le_prime_disjoint I S dis
  refine ⟨q,hq,inc,?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ne
  rw [IsScalarTower.algebraMap_apply A B (B ⧸ q)] at ha
  exact Set.disjoint_left.mp hd (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    (show algebraMap A B a ∈ S from ⟨a,mem_nonZeroDivisors_of_ne_zero ne,rfl⟩)

variable [CharZero k]

private theorem smooth_open_of_dominant {D : Type u} [CommRing D] [IsDomain D]
    [Algebra k D] [Algebra A D] [IsScalarTower k A D] [Algebra.FiniteType A D]
    (inj : Function.Injective (algebraMap A D)) :
    ∃ f : D, f ≠ 0 ∧ Algebra.Smooth A (Localization.Away f) := by
  let K := FractionRing A
  let L := FractionRing D
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have monic : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A D L]
    exact (IsFractionRing.injective D L).comp inj
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr monic
  letI : Algebra K L := FractionRing.liftAlgebra A L
  letI : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : Algebra.FinitePresentation A D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra.IsSmoothAt A (⊥ : Ideal D) :=
    (Algebra.isSmoothAt_bot_iff_isSeparableExtension A D K L).mpr
      (Algebra.isSeparableExtension_of_perfectField K L)
  obtain ⟨f,hf,h⟩ := Algebra.IsSmoothAt.exists_notMem_smooth A (⊥ : Ideal D)
  exact ⟨f,hf,h⟩

private theorem specialize_dominant {D : Type u} [CommRing D] [IsDomain D]
    [Algebra k D] [Algebra A D] [IsScalarTower k A D] [Algebra.FiniteType A D]
    (inj : Function.Injective (algebraMap A D))
    (I : Ideal B) (φ : B →ₐ[A] D) (kills : ∀ b ∈ I, φ b = 0)
    (h : A) (nh : h ≠ 0) :
    ∃ ψ : B →ₐ[k] k, ψ (algebraMap A B h) ≠ 0 ∧ (∀ b ∈ I, ψ b = 0) ∧ Lifts k A I ψ := by
  obtain ⟨f,hf,smooth⟩ := smooth_open_of_dominant k A inj
  let L := Localization.Away f
  letI : Algebra.Smooth A L := smooth
  letI : IsDomain L := Localization.Away.isDomain hf
  letI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k D L,IsScalarTower.algebraMap_apply A D L,
      IsScalarTower.algebraMap_apply k A D]
  letI : Algebra.FiniteType k L := Algebra.FiniteType.trans (R := k) (S := A) (A := L)
    inferInstance inferInstance
  have nz : algebraMap A L h ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply A D L]
    exact (map_ne_zero_iff _ (IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf))).mpr ((map_ne_zero_iff _ inj).mpr nh)
  obtain ⟨ρ,hρ⟩ := rational_away k (algebraMap A L h) nz
  let m : B →ₐ[A] L := (IsScalarTower.toAlgHom A D L).comp φ
  have van (b) (hb : b ∈ I) : m b = 0 :=
    (congrArg (algebraMap D L) (kills b hb)).trans (map_zero _)
  refine ⟨ρ.comp (m.restrictScalars k),?_,?_,lift_through_smooth k A I m van ρ⟩
  · exact fun z => hρ ((congrArg ρ (m.commutes h)).symm.trans z)
  · exact fun b hb => (congrArg ρ (van b hb)).trans (map_zero _)

/-- Given a solution above every rational mark in one principal open, choose
one solution there admitting lifts of all infinitesimal base motions. -/
theorem exists_liftable [Algebra.FiniteType A B] (I : Ideal B) (h : A) (nh : h ≠ 0)
    (hits : ∀ ρ : A →ₐ[k] k, ρ h ≠ 0 → ∃ ψ : B →ₐ[k] k,
      (∀ a, ψ (algebraMap A B a) = ρ a) ∧ ∀ b ∈ I, ψ b = 0) :
    ∃ ψ : B →ₐ[k] k, ψ (algebraMap A B h) ≠ 0 ∧ (∀ b ∈ I, ψ b = 0) ∧ Lifts k A I ψ := by
  obtain ⟨q,hq,inc,inj⟩ := dominant_prime k A I h nh hits
  letI := hq
  letI : Algebra.FiniteType A (B ⧸ q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A q) Ideal.Quotient.mk_surjective
  exact specialize_dominant k A inj I (Ideal.Quotient.mkₐ A q)
    (fun _ hb => Ideal.Quotient.eq_zero_iff_mem.mpr (inc hb)) h nh

end FanoThreefolds.PanelE.GenusBound.Incidence
