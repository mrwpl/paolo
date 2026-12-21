import FanoThreefolds.NativeGenusBoundAffineJets
import FanoThreefolds.NativeGenusBoundRatioChain
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Inner projection measured in the first infinitesimal neighbourhood
of a closed point of the image. At a singular point the loss is larger
than four. In the equality case all first-order relations come from
quadrics in the original system. -/

open Module IsLocalRing

universe u v w z
namespace FanoThreefolds.PanelE.GenusBound.Ratio

noncomputable section

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : Type w} [AddCommGroup V] [Module k V]
    {W : Type z} [AddCommGroup W] [Module k W]

/-- Products of a linear subsystem, taken inside the original target. -/
def pairSpace (μ : V →ₗ[k] V →ₗ[k] W) (U : Submodule k V) : Submodule k W :=
  Submodule.span k (Set.range (fun p : U × U => μ p.1 p.2))

theorem pair_mem (μ : V →ₗ[k] V →ₗ[k] W) (U : Submodule k V) (x y : U) :
    μ x y ∈ pairSpace μ U :=
  Submodule.subset_span ⟨(x,y),rfl⟩

abbrev imageRing {ι : Type*} (r : V →ₗ[k] A) (b : Basis ι k V) :=
  Algebra.adjoin k (Set.range (fun i => r (b i)))

def imageForms {ι : Type*} (r : V →ₗ[k] A) (b : Basis ι k V) :
    V →ₗ[k] imageRing r b :=
  r.codRestrict (imageRing r b).toSubmodule (in_basis_algebra b r)

theorem generate_image {ι : Type*} (r : V →ₗ[k] A) (b : Basis ι k V) :
    Algebra.adjoin k (Set.range (imageForms r b)) = ⊤ := by
  let S := Set.range (fun i => r (b i))
  have gen : Algebra.adjoin k (((↑) : imageRing r b → A) ⁻¹' S) = ⊤ :=
    Algebra.adjoin_adjoin_coe_preimage
  refine top_unique (gen.ge.trans (Algebra.adjoin_mono ?_))
  rintro x ⟨i,hi⟩
  exact ⟨b i,Subtype.ext hi⟩

section Jet
variable {B : Type*} [CommRing B] [Algebra k B]

private theorem jet_multiply (m : Ideal B) (e : (B ⧸ m) ≃ₐ[k] k)
    (x y : B) :
    let p := (Ideal.Quotient.mkₐ k (m^2)).toLinearMap
    let a := e (Ideal.Quotient.mk m x)
    let b := e (Ideal.Quotient.mk m y)
    p (x*y) = a • p y + b • p x - (a*b) • p 1 := by
  intro p a b
  have diff (z : B) : z - algebraMap k B (e (Ideal.Quotient.mk m z)) ∈ m := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.injective
    rw [map_sub,map_sub,map_zero]
    exact sub_eq_zero.mpr (e.commutes _).symm
  rw [← map_smul,← map_smul,← map_smul,← map_add,← map_sub]
  apply Ideal.Quotient.eq.mpr
  have mul : (x - algebraMap k B a) * (y - algebraMap k B b) ∈ m^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (diff x) (diff y)
  have eq : x*y - (a • y + b • x - (a*b) • (1 : B)) =
      (x - algebraMap k B a) * (y - algebraMap k B b) := by
    simp only [Algebra.smul_def,map_mul]
    ring
  exact eq.symm ▸ mul

/-- Linear functions already surject onto the first jets of every
rational point when they contain the constants and generate the algebra. -/
theorem jet_surjective (r : V →ₗ[k] B) (u : V) (one : r u = 1)
    (gen : Algebra.adjoin k (Set.range r) = ⊤) (m : Ideal B) (e : (B ⧸ m) ≃ₐ[k] k) :
    Function.Surjective (((Ideal.Quotient.mkₐ k (m^2)).toLinearMap).comp r) := by
  let p := (Ideal.Quotient.mkₐ k (m^2)).toLinearMap
  let S := LinearMap.range (p.comp r)
  have unit : p 1 ∈ S := ⟨u,congrArg p one⟩
  have all (x : B) (hx : x ∈ Algebra.adjoin k (Set.range r)) : p x ∈ S := by
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨v,rfl⟩ := h
      exact ⟨v,rfl⟩
    | algebraMap a =>
      have eq : algebraMap k B a = a • (1 : B) := by rw [Algebra.smul_def,mul_one]
      rw [eq,map_smul]
      exact S.smul_mem _ unit
    | add x y _ _ ix iy =>
      rw [map_add]
      exact S.add_mem ix iy
    | mul x y _ _ ix iy =>
      rw [show p (x*y) = _ from jet_multiply m e x y]
      exact S.sub_mem (S.add_mem (S.smul_mem _ iy) (S.smul_mem _ ix)) (S.smul_mem _ unit)
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact all x (gen.ge Algebra.mem_top)

/-- The tangent dimension controls the loss even before regularity
is known. In the equality case the local ring is regular. -/
theorem jet_size [IsDomain B] [Algebra.FiniteType k B]
    (big : 3 ≤ ringKrullDim B) (m : Ideal B) [m.IsMaximal] (e : (B ⧸ m) ≃ₐ[k] k) :
    4 ≤ finrank k (B ⧸ m^2) ∧
      (finrank k (B ⧸ m^2) ≤ 4 → IsRegularLocalRing (Localization.AtPrime m)) := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  let R := Localization.AtPrime m
  let ek : k ≃ₐ[k] ResidueField R := e.symm.trans
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal m R).restrictScalars k)
  letI : Module.Finite k (ResidueField R) := Module.Finite.equiv ek.toLinearEquiv
  have res : finrank k (ResidueField R) = 1 := by
    rw [← ek.toLinearEquiv.finrank_eq,finrank_self]
  have dim : 3 ≤ ringKrullDim R := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m R,
      ← (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim k B).1 m]
    exact big
  let n := (maximalIdeal R).spanFinrank
  have lower : 3 ≤ n := by
    have h := dim.trans (ringKrullDim_le_spanFinrank_maximalIdeal R)
    exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp
      (show (((3 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) from h))
  have cot : finrank k (CotangentSpace R) = n := by
    have h := finrank_mul_finrank k (ResidueField R) (CotangentSpace R)
    rw [res,one_mul] at h
    exact h.symm.trans (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R).symm
  have len : finrank k (B ⧸ m^2) = n + 1 := by
    let e2 := (IsLocalization.AtPrime.equivQuotMaximalIdealPow m R 2).restrictScalars k
    rw [e2.toLinearEquiv.finrank_eq,
      Stacks.LocalRing.MaximalIdealSq.finrank_quotient_maximalIdeal_sq k R,cot,res]
  refine ⟨by omega,fun le => IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R ?_⟩
  have le' : ((n : ℕ∞) : WithBot ℕ∞) ≤ (((3 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (show n ≤ 3 by omega))
  exact le'.trans dim

end Jet

variable {ι : Type*}

def mark (r : V →ₗ[k] A) (b : Basis ι k V) (m : Ideal (imageRing r b))
    (e : (imageRing r b ⧸ m) ≃ₐ[k] k) : V →ₗ[k] k :=
  e.toLinearMap.comp ((Ideal.Quotient.mkₐ k m).toLinearMap.comp (imageForms r b))

private theorem mark_zero (r : V →ₗ[k] A) (b : Basis ι k V) (m : Ideal (imageRing r b))
    (e : (imageRing r b ⧸ m) ≃ₐ[k] k) (x : LinearMap.ker (mark r b m e)) :
    imageForms r b x ∈ m := by
  have h : e (Ideal.Quotient.mk m (imageForms r b x)) = 0 := x.property
  exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans (map_zero e).symm))

private theorem jet_kernel (μ : V →ₗ[k] V →ₗ[k] W) (r : V →ₗ[k] A) (T : W →ₗ[k] A)
    (prod : ∀ x y, T (μ x y) = r x * r y) (b : Basis ι k V) (u : V) (one : r u = 1)
    (m : Ideal (imageRing r b)) (e : (imageRing r b ⧸ m) ≃ₐ[k] k) :
    let S := pairSpace μ (LinearMap.ker (mark r b m e))
    LinearMap.ker (S.mkQ.comp (μ u)) ≤
      LinearMap.ker ((Ideal.Quotient.mkₐ k (m^2)).toLinearMap.comp (imageForms r b)) := by
  intro S
  let B := imageRing r b
  let z := imageForms r b
  let L := ((m^2).restrictScalars k).map B.val.toLinearMap
  have sub : S ≤ L.comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have xy : z x * z y ∈ m^2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (mark_zero r b m e x) (mark_zero r b m e y)
    exact ⟨_,xy,(prod x y).symm⟩
  intro x hx
  have sm : μ u x ∈ S := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨w,hw,he⟩ := sub sm
  have unit : T (μ u x) = r x := by rw [prod,one,one_mul]
  have eq : w = z x := Subtype.ext (he.trans unit)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (show z x ∈ m^2 from eq ▸ hw)

variable [FiniteDimensional k V] [FiniteDimensional k W]

/-- A projection from any closed image point, including a point
outside the locus of definition of the inverse rational map. -/
theorem projection_bound [Finite ι] [IsDomain A]
    (μ : V →ₗ[k] V →ₗ[k] W) (r : V →ₗ[k] A) (T : W →ₗ[k] A)
    (prod : ∀ x y, T (μ x y) = r x * r y) (b : Basis ι k V) (u : V) (one : r u = 1)
    (big : 3 ≤ ringKrullDim (imageRing r b)) (m : Ideal (imageRing r b)) [m.IsMaximal]
    (e : (imageRing r b ⧸ m) ≃ₐ[k] k) :
    let U := LinearMap.ker (mark r b m e)
    let S := pairSpace μ U
    finrank k U + 1 = finrank k V ∧ finrank k S + 4 ≤ finrank k W ∧
      (finrank k W ≤ finrank k S + 4 →
        IsRegularLocalRing (Localization.AtPrime m) ∧
        ∀ x, imageForms r b x ∈ m^2 → μ u x ∈ S) := by
  intro U S
  let B := imageRing r b
  let z := imageForms r b
  have zu : z u = 1 := Subtype.ext one
  let ℓ := mark r b m e
  have unit : ℓ u = 1 := by
    change e (Ideal.Quotient.mk m (z u)) = 1
    rw [zu,map_one,map_one]
  have onto : Function.Surjective ℓ := fun c => ⟨c • u,by rw [map_smul,unit,smul_eq_mul,mul_one]⟩
  have dU : finrank k U + 1 = finrank k V := by
    have h := ℓ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,add_comm] at h
    exact h
  let g := S.mkQ.comp (μ u)
  let f := (Ideal.Quotient.mkₐ k (m^2)).toLinearMap.comp z
  have hf : Function.Surjective f := jet_surjective z u zu (generate_image r b) m e
  have sub : LinearMap.ker g ≤ LinearMap.ker f := jet_kernel μ r T prod b u one m e
  have dj := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top] at dj
  have dg := g.finrank_range_add_finrank_ker
  have small : finrank k (LinearMap.range g) ≤ finrank k (W ⧸ S) := Submodule.finrank_le _
  have mono := Submodule.finrank_mono sub
  have total := S.finrank_quotient_add_finrank
  letI : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨low,reg⟩ := jet_size big m e
  refine ⟨dU,by omega,fun cap => ⟨reg (by omega),?_⟩⟩
  have same := Submodule.eq_of_le_of_finrank_le sub (by omega)
  intro x hx
  have kill : x ∈ LinearMap.ker f := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have mem : x ∈ LinearMap.ker g := same.ge kill
  exact (Submodule.Quotient.mk_eq_zero _).mp mem

end
end FanoThreefolds.PanelE.GenusBound.Ratio
