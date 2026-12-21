import FanoThreefolds.APILowGenusRingsUnit09
import FanoThreefolds.DegreeOneSectionRingBridge

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.GradedSections (sectionRing)
open AlgebraicGeometry.GenusOne (gradingK)

universe u
namespace FanoThreefolds.PanelE.API20261207
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

variable {k : Type u} [Field k] {n w : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {A : X.Modules} [Stacks.Ample.IsInvertibleModule X A]

private theorem cover_regular_modulo_base (q p : MvPolynomial (Fin n) k) :
    ∀ x, coverEquation p * x ∈ Ideal.span {rename Fin.castSucc q} → x ∈ Ideal.span {rename Fin.castSucc q} := by
  let I := Ideal.span {q}
  let e := lastPolynomial k n
  let f := (Polynomial.mapRingHom (Ideal.Quotient.mk I)).comp e.toRingEquiv.toRingHom
  have ker (x : MvPolynomial (Fin (n+1)) k) : f x = 0 ↔ x ∈ Ideal.span {rename Fin.castSucc q} := by
    change e x ∈ RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I)) ↔ _
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker, show I = Ideal.span {q} from rfl,
      Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
    change Polynomial.C q ∣ e x ↔ _
    rw [← lastPolynomial_base]
    exact map_dvd_iff e
  have mon : (f (coverEquation p)).Monic := by
    change ((lastPolynomial k n (coverEquation p)).map (Ideal.Quotient.mk I)).Monic
    rw [coverEquation,map_sub,map_pow,lastPolynomial_X,lastPolynomial_base]
    exact (Polynomial.monic_X_pow_sub_C p (by decide : 2 ≠ 0)).map _
  intro x hx
  apply (ker x).mp
  apply mon.isRegular.left
  simpa only [← map_mul,mul_zero] using (ker _).mpr hx

private theorem cover_map_data (φ : MvPolynomial (Fin n) k →ₐ[k] sectionRing A) (z : gradingK A k w)
    (graded : ∀ i, φ (MvPolynomial.X i) ∈ gradingK A k 1)
    (span : ∀ m (t : gradingK A k m), ∃ a b, t.val = φ a + z.val * φ b) :
    (∀ i : Fin (n+1), coverMap φ z.val (MvPolynomial.X i) ∈ gradingK A k (if i.val = n then w else 1)) ∧
    Function.Surjective (coverMap φ z.val) := by
  classical
  let g := coverMap φ z.val
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simpa [coverMap_last] using z.2
    · rw [Fin.val_castSucc, if_neg a.isLt.ne, ← MvPolynomial.rename_X Fin.castSucc a, coverMap_base]
      exact graded a
  · intro x
    change x ∈ g.range
    rw [← DirectSum.sum_support_decompose (gradingK A k) x]
    apply g.range.sum_mem
    intro d _
    obtain ⟨a,b,h⟩ := span d (DirectSum.decompose (gradingK A k) x d)
    refine ⟨rename Fin.castSucc a + MvPolynomial.X (Fin.last n) * rename Fin.castSucc b, ?_⟩
    change coverMap φ z.val (_ + _ * _) = _
    rw [map_add, map_mul, coverMap_last, coverMap_base, coverMap_base]
    exact h.symm

private theorem constant_cover {p : MvPolynomial (Fin n) k} {w : ℕ} (hp : p.IsHomogeneous (w+w)) (hw : 0 < w) :
    constantCoeff (coverEquation p) = 0 := by
  have zp : constantCoeff p = 0 := hp.coeff_eq_zero (d := 0) (by simpa using (show 0 ≠ w+w by omega))
  simp [coverEquation,zp]

theorem weightedCover_single (φ : MvPolynomial (Fin n) k →ₐ[k] sectionRing A) (z : gradingK A k w)
    (p : MvPolynomial (Fin n) k) (hp : p.IsHomogeneous (w+w)) (hw : 0 < w)
    (graded : ∀ i, φ (MvPolynomial.X i) ∈ gradingK A k 1) (base : RingHom.ker φ.toRingHom = ⊥)
    (square : z.val ^ 2 = φ p) (ind : ∀ a b, z.val * φ b = φ a → φ b = 0)
    (span : ∀ m (t : gradingK A k m), ∃ a b, t.val = φ a + z.val * φ b) :
    WeightedPresentation (k := k) A (n+1) 1 (fun i => if i.val = n then w else 1)
      (fun _ => w+w) (fun _ F => DoubleEquation (Fin.last n) F) := by
  let R := MvPolynomial (Fin (n+1)) k
  let f := coverEquation p
  have nz : f ≠ 0 := by intro eq; have h := (coverEquation_shape p).1; change f.coeff _ = 1 at h; simpa [eq] using h
  obtain ⟨gen,onto⟩ := cover_map_data φ z graded span
  refine ⟨fun _ => f,coverMap φ z.val,gen,onto,?_,?_,fun _ => coverEquation_weight w p hp,fun _ => coverEquation_shape p⟩
  · simpa only [base,Ideal.map_bot,bot_sup_eq,Set.range_const] using coverMap_kernel φ z.val p square ind
  · change RingTheory.Sequence.IsRegular R [f]
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff R _).mpr (fun x y h => mul_left_cancel₀ nz h),?_⟩
    rw [Ideal.smul_eq_mul,Ideal.mul_top,Ideal.ofList_singleton]
    apply Ne.symm
    exact ne_top_of_le_ne_top (RingHom.ker_ne_top (constantCoeff : R →+* k))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (constant_cover hp hw)))

theorem weightedCover_pair (φ : MvPolynomial (Fin n) k →ₐ[k] sectionRing A) (z : gradingK A k w)
    (p q : MvPolynomial (Fin n) k) (hp : p.IsHomogeneous (w+w)) (hw : 0 < w) (hq : q.IsHomogeneous 2) (nq : q ≠ 0)
    (graded : ∀ i, φ (MvPolynomial.X i) ∈ gradingK A k 1) (base : RingHom.ker φ.toRingHom = Ideal.span {q})
    (square : z.val ^ 2 = φ p) (ind : ∀ a b, z.val * φ b = φ a → φ b = 0)
    (span : ∀ m (t : gradingK A k m), ∃ a b, t.val = φ a + z.val * φ b) :
    WeightedPresentation (k := k) A (n+1) 2 (fun i => if i.val = n then w else 1)
      (fun i => if i.val = 0 then 2 else w+w)
      (fun i F => if i.val = 0 then NoCoverVariable (Fin.last n) F else DoubleEquation (Fin.last n) F) := by
  classical
  let R := MvPolynomial (Fin (n+1)) k
  let r := rename Fin.castSucc q
  let f := coverEquation p
  let forms : Fin 2 → R := ![r,f]
  have nr : r ≠ 0 := fun h => nq (MvPolynomial.rename_injective _ (Fin.castSucc_injective n)
    (h.trans (map_zero (rename Fin.castSucc)).symm))
  have rng : Set.range forms = {r,f} := Matrix.range_cons_cons_empty r f ![]
  obtain ⟨gen,onto⟩ := cover_map_data φ z graded span
  refine ⟨forms,coverMap φ z.val,gen,onto,?_,?_,?_,?_⟩
  · rw [coverMap_kernel φ z.val p square ind,base,Ideal.map_span,Set.image_singleton,rng,Ideal.span_insert]
    rfl
  · change RingTheory.Sequence.IsRegular R [r,f]
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_append_iff R [r] [f]).mpr ⟨
      (RingTheory.Sequence.isWeaklyRegular_singleton_iff R _).mpr (fun x y h => mul_left_cancel₀ nr h),?_⟩,?_⟩
    · rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.ofList_singleton]
      exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 (cover_regular_modulo_base q p)
    · rw [Ideal.smul_eq_mul,Ideal.mul_top,Ideal.ofList_cons,Ideal.ofList_singleton]
      apply Ne.symm
      apply ne_top_of_le_ne_top (RingHom.ker_ne_top (constantCoeff : R →+* k))
      refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (constant_cover hp hw)))
      change constantCoeff (rename Fin.castSucc q) = 0
      rw [constantCoeff_rename]
      exact hq.coeff_eq_zero (d := 0) (by simp)
  · intro i; fin_cases i
    · exact base_weight w q hq
    · exact coverEquation_weight w p hp
  · intro i; fin_cases i
    · exact base_noCover q
    · exact coverEquation_shape p

end
end FanoThreefolds.PanelE.API20261207

