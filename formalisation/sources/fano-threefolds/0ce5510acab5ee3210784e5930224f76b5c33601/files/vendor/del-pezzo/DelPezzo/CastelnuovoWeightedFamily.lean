import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import StacksFrontier.AlgebraicGeometry.HomogeneousQuotient.Basic
import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.PolynomialQuotientBaseChange
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.ProjFlat

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.RingTheory.HomogeneousQuotient
open scoped TensorProduct

universe u

namespace DelPezzo.WeightedHypersurface

noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- A polynomial equation homogeneous for a specified system of natural weights. -/
structure Equation (R : Type u) [CommRing R] {ι : Type} (w : ι → ℕ) (d : ℕ) where
  polynomial : MvPolynomial ι R
  homogeneous : polynomial.IsWeightedHomogeneous w d

namespace Equation

variable {R : Type u} [CommRing R] {ι : Type} {w : ι → ℕ} {d : ℕ} (W : Equation R w d)

def ideal : HomogeneousIdeal (weightedHomogeneousSubmodule R w) :=
  ⟨Ideal.span {W.polynomial}, Ideal.homogeneous_span _ _ (by
    rintro a ha
    obtain rfl : a = W.polynomial := Set.mem_singleton_iff.mp ha
    exact ⟨d, W.homogeneous⟩)⟩

abbrev coordinateRing := MvPolynomial ι R ⧸ W.ideal.toIdeal

abbrev grading := quotientGrading (weightedHomogeneousSubmodule R w) W.ideal

abbrev model : Scheme.{u} := AlgebraicGeometry.Proj W.grading

/-- The structure map includes the coefficient ring into the degree-zero part. -/
def toSpec : W.model ⟶ Spec (.of R) :=
  Proj.toSpecZero W.grading ≫ Spec.map (CommRingCat.ofHom (algebraMap R (W.grading 0)))

private theorem weighted_map {S : Type u} [CommRing S] (φ : R →+* S)
    {p : MvPolynomial ι R} {m : ℕ} (hp : p.IsWeightedHomogeneous w m) :
    (MvPolynomial.map φ p).IsWeightedHomogeneous w m := by
  intro b hb
  apply hp
  intro h
  exact hb (by rw [MvPolynomial.coeff_map, h, map_zero])

/-- Map the coefficients of the equation with the weights and degree fixed. -/
def map {S : Type u} [CommRing S] (φ : R →+* S) : Equation S w d :=
  ⟨MvPolynomial.map φ W.polynomial, weighted_map φ W.homogeneous⟩

section CoefficientChange

variable (S : Type u) [CommRing S] [Algebra R S]

private def tensorRingEquiv :
    S ⊗[R] W.coordinateRing ≃+* (W.map (algebraMap R S)).coordinateRing :=
  (Algebra.TensorProduct.comm R S W.coordinateRing).toRingEquiv.trans
    (MvPolynomial.quotientSpanTensorEquiv R S ι W.polynomial).toRingEquiv

private theorem tensorRingEquiv_tmul (s : S) (p : MvPolynomial ι R) :
    W.tensorRingEquiv S (s ⊗ₜ[R] Ideal.Quotient.mk W.ideal.toIdeal p) =
      Ideal.Quotient.mk (W.map (algebraMap R S)).ideal.toIdeal
        (s • MvPolynomial.map (algebraMap R S) p) := by
  change Ideal.Quotient.mk _ (MvPolynomial.tensorEquivOfBaseChange R S ι (p ⊗ₜ[R] s)) = _
  rw [MvPolynomial.tensorEquivOfBaseChange_tmul]
  rfl

private def tensorAlgEquiv :
    S ⊗[R] W.coordinateRing ≃ₐ[S] (W.map (algebraMap R S)).coordinateRing where
  __ := W.tensorRingEquiv S
  commutes' s := by
    change W.tensorRingEquiv S (s ⊗ₜ[R] Ideal.Quotient.mk W.ideal.toIdeal 1) = _
    rw [tensorRingEquiv_tmul, map_one, MvPolynomial.smul_eq_C_mul, mul_one]
    rfl

private def tensorGradedHom :
    Stacks.ProjBaseChange.grading W.grading S →+*ᵍ (W.map (algebraMap R S)).grading where
  __ := (W.tensorAlgEquiv S).toRingHom
  map_mem {m z} hz := by
    have hmap : Submodule.map (W.tensorAlgEquiv S).toLinearMap ((W.grading m).baseChange S) ≤
        (W.map (algebraMap R S)).grading m := by
      rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      obtain ⟨p, hp, rfl⟩ := (mem_quotientGrading_iff _ _).1 hy
      change W.tensorRingEquiv S (1 ⊗ₜ[R] Ideal.Quotient.mk W.ideal.toIdeal p) ∈ _
      rw [tensorRingEquiv_tmul, one_smul]
      exact quotientGrading_mk_mem _ _ (weighted_map (algebraMap R S) hp)
    exact hmap (Submodule.mem_map_of_mem hz)

private def inverseTensorGradedHom :
    (W.map (algebraMap R S)).grading →+*ᵍ Stacks.ProjBaseChange.grading W.grading S where
  __ := (W.tensorAlgEquiv S).symm.toRingHom
  map_mem {m z} hz := by
    obtain ⟨y, hy⟩ := Proj.gradedAddHom_surjective_of_surjective (W.tensorGradedHom S)
      (W.tensorAlgEquiv S).surjective m ⟨z, hz⟩
    have h : W.tensorAlgEquiv S y = z := congrArg Subtype.val hy
    change (W.tensorAlgEquiv S).symm z ∈ _
    rw [← h, AlgEquiv.symm_apply_apply]
    exact y.2

end CoefficientChange

/-- The projective weighted hypersurface obtained by applying a coefficient
homomorphism to its equation is the actual cartesian coefficient fibre. -/
theorem exists_isPullback_map {S : Type u} [CommRing S] (φ : R →+* S) :
    ∃ j : (W.map φ).model ⟶ W.model,
      IsPullback j (W.map φ).toSpec W.toSpec (Spec.map (CommRingCat.ofHom φ)) := by
  letI : Algebra R S := φ.toAlgebra
  let V := W.map (algebraMap R S)
  let e := W.tensorGradedHom S
  let e' := W.inverseTensorGradedHom S
  let he := Proj.irrelevant_le_map_of_surjective e (W.tensorAlgEquiv S).surjective
  let he' := Proj.irrelevant_le_map_of_surjective e' (W.tensorAlgEquiv S).symm.surjective
  letI : IsIso (Proj.map e he) := Proj.isIso_map he he'
    (GradedRingHom.ext fun x => (W.tensorAlgEquiv S).symm_apply_apply x)
    (GradedRingHom.ext fun x => (W.tensorAlgEquiv S).apply_symm_apply x)
  let q := Proj.toSpecZero (Stacks.ProjBaseChange.grading W.grading S) ≫
    Spec.map (CommRingCat.ofHom (algebraMap S (Stacks.ProjBaseChange.grading W.grading S 0)))
  have hzero : e.gradedZeroRingHom.comp (algebraMap S (Stacks.ProjBaseChange.grading W.grading S 0)) =
      algebraMap S (V.grading 0) :=
    RingHom.ext fun a => Subtype.ext ((W.tensorAlgEquiv S).commutes a)
  have hq : Proj.map e he ≫ q = V.toSpec := by
    dsimp only [q, toSpec]
    rw [Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hzero]
  have h : IsPullback (Proj.map e he) V.toSpec q (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id] using hq⟩
  have hs := h.paste_horiz (Stacks.ProjBaseChange.isPullback_map_Spec W.grading S)
  rw [Category.id_comp] at hs
  change ∃ j : V.model ⟶ W.model,
    IsPullback j V.toSpec W.toSpec (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  exact ⟨_, hs⟩

/-- A positively weighted polynomial hypersurface is proper over its coefficient ring. -/
theorem isProper_toSpec [Finite ι] (hw : ∀ i, w i ≠ 0) : IsProper W.toSpec := by
  letI : Module.Finite R (weightedHomogeneousSubmodule R w 0) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.weightedHomogeneousSubmodule_fg R w hw 0)
  letI : Module.Finite R (W.grading 0) := by
    let q := (W.ideal.toIdeal.restrictScalars R).mkQ
    exact (Module.Finite.iff_fg (N := (weightedHomogeneousSubmodule R w 0).map q)).mpr
      ((MvPolynomial.weightedHomogeneousSubmodule_fg R w hw 0).map q)
  exact Proj.isProper_toSpecZero_comp_algebraMap W.grading

/-- The finitely many variables and the single relation give finite presentation. -/
theorem finitePresentation_toSpec [Finite ι] : FinitePresentation W.toSpec := by
  letI : Algebra.FinitePresentation R W.coordinateRing :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton W.polynomial)
  exact Proj.finitePresentation_toSpecZero_comp_algebraMap W.grading

/-- The projection onto each homogeneous piece splits its inclusion into the
coordinate algebra, so flatness of the whole algebra suffices for flatness of Proj. -/
theorem flat_toSpec_of_flat_coordinateRing [Module.Flat R W.coordinateRing] : Flat W.toSpec := by
  apply Proj.flat_toSpecZero_comp_algebraMap
  intro m
  apply Module.Flat.of_retract (W.grading m).subtype
    ((DirectSum.component R ℕ (fun j => ↥(W.grading j)) m).comp (DirectSum.decomposeLinearEquiv W.grading).toLinearMap)
  exact LinearMap.ext fun x => Subtype.ext (DirectSum.decompose_of_mem_same _ x.2)

/-- A monic presentation in one of the variables makes the weighted hypersurface
flat over its coefficient ring. In particular this applies to both double-cover forms. -/
theorem flat_toSpec_of_variable_power_sub (i : ι) (m : ℕ) (hm : m ≠ 0) (G : MvPolynomial ι R)
    (hG : i ∉ G.vars) (hW : W.polynomial = MvPolynomial.X i ^ m - G) : Flat W.toSpec := by
  classical
  let A := MvPolynomial {j : ι // j ≠ i} R
  let E : MvPolynomial ι R ≃ₐ[R] Polynomial A :=
    (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe i).symm).trans (MvPolynomial.optionEquivLeft R _)
  have he : E.symm.toAlgHom.comp Polynomial.CAlgHom = MvPolynomial.rename (↑) := by
    ext j
    simp [E, A]
  obtain ⟨G', hG'⟩ : G ∈ (E.symm.toAlgHom.comp Polynomial.CAlgHom).range :=
    he ▸ MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ Subtype.val_injective
      (by simpa [Set.subset_def])
  have hconst : E G = Polynomial.C G' := by
    rw [← hG']
    exact E.apply_symm_apply _
  have hvar : E (MvPolynomial.X i) = Polynomial.X := by
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.optionSubtypeNe_symm_self]
    exact MvPolynomial.optionEquivLeft_X_none R {j : ι // j ≠ i}
  have hmonic : (E W.polynomial).Monic := by
    rw [hW, map_sub, map_pow, hvar, hconst]
    exact Polynomial.monic_X_pow_sub_C _ hm
  let Q : W.coordinateRing ≃ₐ[R] AdjoinRoot (E W.polynomial) :=
    Ideal.quotientEquivAlg _ _ E (by
      change Ideal.span {E W.polynomial} = (Ideal.span {W.polynomial}).map E.toRingHom
      rw [Ideal.map_span, Set.image_singleton] <;> rfl)
  letI : Module.Free A (AdjoinRoot (E W.polynomial)) := Module.Free.of_basis (AdjoinRoot.powerBasisAux' hmonic)
  letI : Module.Free R A := inferInstanceAs (Module.Free R (MvPolynomial {j : ι // j ≠ i} R))
  letI : Module.Free R (AdjoinRoot (E W.polynomial)) := Module.Free.trans (S := A)
  letI : Module.Flat R W.coordinateRing := Module.Flat.of_linearEquiv Q.toLinearEquiv
  exact W.flat_toSpec_of_flat_coordinateRing

end Equation

end

end DelPezzo.WeightedHypersurface
