import DelPezzo.CastelnuovoHypersurfaceFamily
import DelPezzo.CastelnuovoMarkedHypersurface
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.KerQuotient
import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.HomogeneousIdealSheaf

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj (homogeneousIdealSheaf degreeSection twistingSheaf)

universe u

namespace DelPezzo.LowDegreeIncidence.Cubic

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj

/-- The degree-three monomials, in the order of the coefficient scheme. -/
private def triples : Fin 20 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0,0,2), (0,1,2), (1,1,2), (0,0,3), (0,1,3), (1,1,3), (0,2,2), (1,2,2),
    (0,2,3), (1,2,3), (0,3,3), (1,3,3), (2,2,2), (2,2,3), (2,3,3), (3,3,3),
    (0,0,0), (0,0,1), (0,1,1), (1,1,1)]

private def cubicIndex (i : Fin 20) : {m : Fin 4 →₀ ℕ | m.degree = 3} :=
  ⟨Finsupp.single (triples i).1 1 + Finsupp.single (triples i).2.1 1 + Finsupp.single (triples i).2.2 1,
    by simp⟩

private theorem cubicIndex_injective : Function.Injective cubicIndex := by
  let c (i : Fin 20) := 4 ^ (triples i).1.val + 4 ^ (triples i).2.1.val + 4 ^ (triples i).2.2.val
  let v (m : Fin 4 →₀ ℕ) := m 0 + 4 * m 1 + 16 * m 2 + 64 * m 3
  have he (i : Fin 20) : v (cubicIndex i).1 = c i := by
    fin_cases i <;> norm_num [c, v, cubicIndex, triples, Finsupp.single_apply]
  have hu : ∀ i j : Fin 20, c i = c j → i = j := by decide
  intro i j hij
  exact hu i j ((he i).symm.trans ((congrArg (fun b => v b.1) hij).trans (he j)))

private def cubicIndexEquiv : Fin 20 ≃ {m : Fin 4 →₀ ℕ | m.degree = 3} := by
  have h : Nat.card {m : Fin 4 →₀ ℕ | m.degree = 3} = 20 := by
    rw [MvPolynomial.nat_card_degree_eq]
    decide
  letI := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  exact Equiv.ofBijective cubicIndex ((Nat.bijective_iff_injective_and_card _).2
    ⟨cubicIndex_injective, by rw [Nat.card_fin, h]⟩)

private def translateCoefficients {R : Type u} [CommRing R] (c : Fin 20 → R) (i : Fin 20) : R :=
  if i = 0 ∨ i = 5 then c i - 1 else c i

private theorem form_translateCoefficients {R : Type u} [CommRing R] (c : Fin 20 → R) :
    (homogeneousForm (translateCoefficients c) : MvPolynomial (Fin 4) R) =
      ∑ i : Fin 20, C (c i) * (X (triples i).1 * X (triples i).2.1 * X (triples i).2.2) := by
  change form _ _ _ _ _ = _
  simp [Fin.sum_univ_succ, form, normalTerms, translateCoefficients, triples]
  ring

/-- The translated twenty-parameter family contains every homogeneous cubic, over
any commutative ring, with equality of its actual homogeneous form. -/
theorem homogeneousForm_surjective {R : Type u} [CommRing R] :
    Function.Surjective (homogeneousForm (R := R)) := by
  classical
  intro F
  let b := (basisHomogeneousSubmodule (Fin 4) R 3).reindex cubicIndexEquiv.symm
  have hb (i : Fin 20) : (b i : MvPolynomial (Fin 4) R) =
      X (triples i).1 * X (triples i).2.1 * X (triples i).2.2 := by
    rw [show b i = basisHomogeneousSubmodule (Fin 4) R 3 (cubicIndex i) from Module.Basis.reindex_apply _ _ _,
      MvPolynomial.coe_basisHomogeneousSubmodule_apply]
    change monomial (_ + _ + _) 1 = _
    rw [monomial_add_single, monomial_add_single, pow_one, pow_one]
    rfl
  let c (i : Fin 20) := b.repr F i
  refine ⟨translateCoefficients c, Subtype.ext ((form_translateCoefficients c).trans ?_)⟩
  have he := congrArg Subtype.val (b.sum_repr F)
  simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower,
    MvPolynomial.smul_eq_C_mul, hb, c] using he

variable {k : Type u} [Field k]

/-- The standard graded quotient presenting the marked cubic and the closed zero
subscheme of its cubic section are isomorphic over `k`. -/
theorem exists_quotientIso_family (a : Fin 20 → k) :
    ∃ e : (equation a).model ≅ (familyIdeal a).subscheme,
      e.hom ≫ familyToBase a = (equation a).toField := by
  let H := equation a
  let G := polyGrading k 3
  let φ : G →+*ᵍ H.grading := Stacks.RingTheory.HomogeneousQuotient.quotientMk G H.ideal
  have hs : Function.Surjective φ := Ideal.Quotient.mk_surjective
  let hj := AlgebraicGeometry.Proj.irrelevant_le_map_of_surjective φ hs
  let j := AlgebraicGeometry.Proj.map φ hj
  letI : IsClosedImmersion j := AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective hj hs
  let I := Stacks.GradedKerQuotient.homogeneousKer G H.grading φ
  have hI : I.toIdeal = Ideal.span {(homogeneousForm a : MvPolynomial (Fin 4) k)} :=
    Stacks.RingTheory.HomogeneousQuotient.ker_quotientMk G H.ideal
  have hjI : j.ker = homogeneousIdealSheaf G I := by
    change (AlgebraicGeometry.Proj.map φ hj).ker = _
    rw [Stacks.GradedKerQuotient.projMap_eq G H.grading φ hs hj, Scheme.Hom.ker_comp_of_isIso]
    rfl
  letI := ProjectiveSpectrum.Proj.algebraicGeometry_isInvertible_twistingSheaf G
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) (3 : ℤ)
  have hZ : homogeneousIdealSheaf G I = familyIdeal a := by
    let v : Unit → MvPolynomial (Fin 4) k := fun _ => homogeneousForm a
    let m : Unit → ℕ := fun _ => 3
    have hv (l : Unit) : v l ∈ G (m l • 1) := (homogeneousForm a).2
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun i : Fin 4 => ⟨AlgebraicGeometry.Proj.basicOpen G (X i),
        AlgebraicGeometry.Proj.isAffineOpen_basicOpen G _ (isHomogeneous_X k i) Nat.one_pos⟩)
      (Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k 3) fun i => ?_
    rw [ProjectiveSpectrum.Proj.homogeneousIdealSheaf_ideal_basicOpen_eq_span_range G I
      (isHomogeneous_X k i) Nat.one_pos v m hv (by simpa only [v, Set.range_const] using hI)]
    refine Eq.trans ?_ (ProjectiveSpectrum.Proj.zeroScheme_degreeSection_ideal_basicOpen G
      (isHomogeneous_X k i) Nat.one_pos 3 ⟨v (), hv ()⟩).symm
    apply congrArg Ideal.span
    exact Set.range_eq_singleton (fun j : Unit => by cases j; rfl)
  have hz : j.ker = familyIdeal a := hjI.trans hZ
  let g := IsClosedImmersion.lift (familyIdeal a).subschemeι j
    (by rw [Scheme.IdealSheafData.ker_subschemeι, hz])
  have hgIso : IsIso g := IsClosedImmersion.isIso_lift (familyIdeal a).subschemeι j
    (by rw [Scheme.IdealSheafData.ker_subschemeι, hz])
  have hg : g ≫ (familyIdeal a).subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  have hzero : φ.gradedZeroRingHom.comp (algebraMap k (G 0)) = algebraMap k (H.grading 0) := by
    ext1 r
    rfl
  refine ⟨@asIso _ _ _ _ g hgIso, ?_⟩
  change g ≫ (familyIdeal a).subschemeι ≫ projModelToSpec k 3 = _
  rw [← Category.assoc, hg, ← toSpecZero_comp_Spec_map_ofHom_algebraMap]
  change AlgebraicGeometry.Proj.map φ hj ≫ AlgebraicGeometry.Proj.toSpecZero G ≫ Spec.map _ = _
  rw [AlgebraicGeometry.Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hzero]
  rfl

end

end DelPezzo.LowDegreeIncidence.Cubic
