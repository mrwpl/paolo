module
public import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension
public import StacksFrontier.RingTheory.Smooth.JacobianCriterion
public import StacksFrontier.RingTheory.Smooth.LocallyStandardSmoothDimension
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section
open MvPolynomial
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Jets
variable {k : Type u} [Field k] {σ : Type u} [Finite σ] {m : ℕ}
noncomputable abbrev Ring (f : Fin m → MvPolynomial σ k) := MvPolynomial σ k ⧸ Ideal.span (Set.range f)
def Full (f : Fin m → MvPolynomial σ k) : Prop := ∀ (x : σ → k), (∀ i, eval x (f i) = 0) →
  ∃ e : Fin m ↪ σ, (Matrix.of fun a b : Fin m => eval x (pderiv (e a) (f b))).det ≠ 0
private noncomputable abbrev pres (f : Fin m → MvPolynomial σ k) : Algebra.Presentation k (Ring f) σ (Fin m) := Algebra.Presentation.naive (v := f)
private theorem jac_eq (f : Fin m → MvPolynomial σ k) (e : Fin m ↪ σ) :
    (Algebra.PreSubmersivePresentation.mk (pres f) e e.injective).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range f)) ((Matrix.of fun a b : Fin m => pderiv (e a) (f b)).det) := by
  classical
  let I := Ideal.span (Set.range f)
  let P := pres f
  have quotient (g : MvPolynomial σ k) : algebraMap P.Ring (Ring f) g = Ideal.Quotient.mk I g := by
    rw [Algebra.Generators.algebraMap_apply]
    have ev : (aeval P.val : MvPolynomial σ k →ₐ[k] Ring f) = Ideal.Quotient.mkₐ k I := by
      apply algHom_ext; intro j; simp [P,Algebra.Presentation.naive,Algebra.Generators.naive_val] <;> rfl
    exact DFunLike.congr_fun ev g
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,quotient]
  apply congrArg (Ideal.Quotient.mk I); apply congrArg Matrix.det; ext a b
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]; rfl

theorem dimension (f : Fin m → MvPolynomial σ k) {d : ℕ} (cards : Nat.card σ = d+m)
    (nt : Nontrivial (Ring f)) (upper : ringKrullDim (Ring f) ≤ d) : ringKrullDim (Ring f) = d := by
  obtain ⟨q,hq,inc⟩ := Ideal.exists_le_maximal _ (Ideal.Quotient.nontrivial_iff.mp nt)
  letI : q.IsMaximal := hq
  have h := Ideal.height_le_ringKrullDim_quotient_add_encard (p := q) (Set.range f) (Ideal.span_le.mp inc)
  have card : (Set.range f).encard ≤ m := by simpa [Set.image_univ,ENat.card_eq_coe_natCard] using Set.encard_image_le f Set.univ
  rw [Stacks.MvPolynomial.height_eq_natCard_of_isMaximal k σ q,cards] at h
  have lo : ((d + m : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Ring f) + m := h.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr card))
  generalize ringKrullDim (Ring f) = b at lo upper ⊢
  have nb : b ≠ ⊥ := by rintro rfl; simp at lo
  lift b to ℕ∞ using nb with e
  have hi : e ≤ (d:ℕ∞) := WithBot.coe_le_coe.mp upper
  have ht : e ≠ ⊤ := by rintro rfl; simp at hi
  lift e to ℕ using ht with n
  have h₁ : n ≤ d := by exact_mod_cast hi
  have h₂ : d+m ≤ n+m := by exact_mod_cast lo
  obtain rfl : n = d := by omega
  rfl

private theorem fiberDim (f : Fin m → MvPolynomial σ k) {d : ℕ} (cards : Nat.card σ = d+m)
    (upper : ringKrullDim (Ring f) ≤ d) (p : Ideal k) [p.IsPrime] (nt : Nontrivial (p.Fiber (Ring f))) :
    ringKrullDim (p.Fiber (Ring f)) + Nat.card (Fin m) = Nat.card σ := by
  have hp : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right (Ideal.IsPrime.ne_top ‹_›)
  subst p
  let A := Ring f
  let e := AlgEquiv.ofBijective (Algebra.ofId k ((⊥ : Ideal k).ResidueField))
    ⟨(algebraMap k _).injective, Ideal.algebraMap_residueField_surjective ⊥⟩
  let E : (⊥ : Ideal k).Fiber A ≃ₐ[k] A := (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans (Algebra.TensorProduct.lid k _)
  letI := nt
  rw [ringKrullDim_eq_of_ringEquiv E.toRingEquiv,dimension f cards E.toRingEquiv.injective.nontrivial upper,cards]
  simp

theorem full_of_smooth (f : Fin m → MvPolynomial σ k) {d : ℕ} (cards : Nat.card σ = d+m)
    (hs : Algebra.Smooth k (Ring f)) (upper : ringKrullDim (Ring f) ≤ d) : Full f := by
  classical
  letI := Fintype.ofFinite σ
  intro x hx
  let I := Ideal.span (Set.range f)
  let A := Ring f
  letI : Algebra.Smooth k A := hs
  let φ : A →+* k := Ideal.Quotient.lift I (eval x) (fun _ h => RingHom.mem_ker.mp ((Ideal.span_le.mpr (by
    rintro _ ⟨i,rfl⟩; exact RingHom.mem_ker.mpr (hx i)) : I ≤ RingHom.ker (eval x)) h))
  let q := RingHom.ker φ
  letI : q.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨e,he⟩ := ((pres f).isSmoothAt_iff_exists_jacobian_notMem (fiberDim f cards upper) q).1 (inferInstance : Algebra.IsSmoothAt k q)
  refine ⟨e,fun h => he ?_⟩
  rw [jac_eq]; apply RingHom.mem_ker.mpr
  change eval x ((Matrix.of fun a b : Fin m => pderiv (e a) (f b)).det) = 0
  rw [RingHom.map_det]; exact h

theorem local_of_full [IsAlgClosed k] (f : Fin m → MvPolynomial σ k) (full : Full f) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (Nat.card σ-m)) (algebraMap k (Ring f)) := by
  classical
  letI := Fintype.ofFinite σ
  let I := Ideal.span (Set.range f)
  let A := Ring f
  let E (e : Fin m ↪ σ) := Algebra.PreSubmersivePresentation.mk (pres f) e e.injective
  let g := fun e : Fin m ↪ σ => (E e).jacobian
  refine ⟨Set.range g, ?_, ?_⟩
  · by_contra h
    obtain ⟨q,hq,inc⟩ := Ideal.exists_le_maximal _ h
    letI : q.IsMaximal := hq
    let q' := Ideal.comap (Ideal.Quotient.mk I) q
    have hq' : q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨x,heval⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hq'
    have point (p : MvPolynomial σ k) : Ideal.Quotient.mk I p ∈ q ↔ eval x p = 0 := by
      change p ∈ q' ↔ _; rw [heval,MvPolynomial.mem_vanishingIdeal_singleton_iff]; rfl
    obtain ⟨e,he⟩ := full x (fun i => (point _).1 (by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))]; exact q.zero_mem))
    have ht := inc (Ideal.subset_span (Set.mem_range_self e))
    change (E e).jacobian ∈ q at ht
    rw [jac_eq] at ht
    have zero := (point _).1 ht
    rw [RingHom.map_det] at zero; exact he zero
  · rintro _ ⟨e,rfl⟩
    let z := g e
    let T := Localization.Away z
    have unit : IsUnit (algebraMap A T z) := IsLocalization.map_units T (⟨z, Submonoid.mem_powers z⟩ : Submonoid.powers z)
    let L := Algebra.PreSubmersivePresentation.localizationAway T z
    have hj : IsUnit (L.comp (E e)).jacobian := by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,Algebra.PreSubmersivePresentation.localizationAway_jacobian,Algebra.smul_def]; exact unit.mul unit
    rw [← IsScalarTower.algebraMap_eq k A T,RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact (Algebra.SubmersivePresentation.mk _ hj).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension,Nat.card_sum] <;> omega)
end FanoThreefolds.PanelE.API20261208.GenusEight.Jets
end
