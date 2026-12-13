import FanoThreefolds.PanelBRemainingProposals
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.UnitTuple

open CategoryTheory AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading mem_span_X_of_mem_homogeneousSubmodule)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

variable {k K : Type u} [Field k] [Field K]

/-- Form the cubic over the field of definition using all its monomial coefficients. -/
def cubicOfFieldTuple (c : CubicExponents → K) : polyGrading K 4 3 :=
  ∑ e : CubicExponents, c e • monomialCubic K e

theorem coefficientTuple_cubicOfFieldTuple (c : CubicExponents → K) (e : CubicExponents) :
    coefficientTuple K (cubicOfFieldTuple c) (0,e) = c e := by
  classical
  simp only [coefficientTuple, cubicOfFieldTuple, Submodule.coe_sum, Submodule.coe_smul,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, monomialCubic, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    have h : j.val ≠ e.val := fun eq => hj (Subtype.ext eq)
    simp [h, h.symm]
  · simp

/-- Every field-valued point of coefficient space belongs entirely to a standard chart. -/
theorem exists_coefficient_chart (q : Spec (.of K) ⟶ coefficientProjectiveSpace k) :
    ∃ e : CubicExponents,
      q ⁻¹ᵁ Proj.basicOpen (coefficientGrading k) (X (0,e)) = ⊤ := by
  let G := coefficientGrading k
  have cover : (⨆ i : CoefficientIndex, Proj.basicOpen G (X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top G (fun i : CoefficientIndex => X i)
      ((HomogeneousIdeal.toIdeal_irrelevant_le G).2 fun _ hd _ hf =>
        mem_span_X_of_mem_homogeneousSubmodule hd hf)
  obtain ⟨⟨i,e⟩,he⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (cover.ge (Set.mem_univ (q (IsLocalRing.closedPoint K))))
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  refine ⟨e,top_unique fun x _ => ?_⟩
  obtain rfl := Subsingleton.elim x (IsLocalRing.closedPoint K)
  exact he

abbrev fieldCoefficientSection (q : Spec (.of K) ⟶ coefficientProjectiveSpace k)
    (e : CubicExponents) :
    Γ((Scheme.Modules.pullback q).obj (coefficientLine k), ⊤) :=
  pullbackGlobalSections q (coefficientLine k)
    (degreeSection (coefficientGrading k) 1 (coefficientLinearForm k e))

/-- Normalize the pulled-back coefficient line at any field point. The resulting cubic
has a coefficient literally equal to one, and every coordinate section is its
corresponding scalar in the same trivialization. No closedness or algebraic closure
of the field point is required. -/
theorem exists_normalized_field_cubic (q : Spec (.of K) ⟶ coefficientProjectiveSpace k) :
    ∃ (F : polyGrading K 4 3) (e : CubicExponents)
      (v : (Scheme.Modules.pullback q).obj (coefficientLine k) ≅
        Stacks.Ample.unitModule (Spec (.of K))),
      F.val ≠ 0 ∧ coefficientTuple K F (0,e) = 1 ∧ ∀ b : CubicExponents,
        (Scheme.ΓSpecIso (.of K)).hom.hom
          (show Γ(Spec (.of K), ⊤) from v.hom.app ⊤ (fieldCoefficientSection q b)) =
        coefficientTuple K F (0,b) := by
  classical
  obtain ⟨e,he⟩ := exists_coefficient_chart q
  let T := Spec (.of K)
  let M : T.Modules := (Scheme.Modules.pullback q).obj (coefficientLine k)
  letI : Stacks.Ample.IsInvertibleModule T M := Stacks.Divisors.pullback_isInvertible q (coefficientLine k)
  let s : Γ(M, ⊤) := fieldCoefficientSection q e
  have hn : ∀ x : T, x ∈ Stacks.NonvanishingOpen.nonvanishingOpen T M s := by
    intro x
    refine Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections q (coefficientLine k)
      (degreeSection (coefficientGrading k) 1 (coefficientLinearForm k e)) (x := x) ?_
    have nv := Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      (coefficientGrading k) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top CoefficientIndex k)
      (d := 1) Nat.one_pos 1 (coefficientLinearForm k e)
    exact nv.ge (he.ge (Set.mem_univ x))
  let O := Stacks.Ample.unitModule T
  let φ : O ⟶ M := M.unitHomEquiv.symm (Stacks.Divisors.sectionsOfTop M s)
  have hφiso : IsIso φ := Stacks.ProjectiveSpaceModuli.isIso_unitHomEquiv_symm_sectionsOfTop M s hn
  let v : M ≅ O := (@asIso _ _ _ _ φ hφiso).symm
  let c (b : CubicExponents) : K := (Scheme.ΓSpecIso (.of K)).hom.hom
    (show Γ(T, ⊤) from Scheme.Modules.Hom.app v.hom ⊤ (fieldCoefficientSection q b))
  let one : Γ(O, ⊤) := (1 : Γ(T, ⊤))
  have hφ : Scheme.Modules.Hom.app φ ⊤ one = s := by
    refine (Scheme.Modules.unitHomEquiv_symm_app_apply M (Stacks.Divisors.sectionsOfTop M s) ⊤ 1).trans ?_
    rw [one_smul, Stacks.Divisors.sectionsOfTop_eval_top]
    change M.presheaf.map (𝟙 _) _ = _
    rw [M.presheaf.map_id]
    rfl
  have hc : c e = 1 := by
    have hinv : Scheme.Modules.Hom.app v.hom ⊤ s = one :=
      (congrArg (Scheme.Modules.Hom.app v.hom ⊤) hφ.symm).trans
        (congrArg (fun f : O ⟶ O => Scheme.Modules.Hom.app f ⊤ one) v.inv_hom_id)
    exact (congrArg (Scheme.ΓSpecIso (.of K)).hom.hom hinv).trans (map_one _)
  let F := cubicOfFieldTuple c
  have eone : coefficientTuple K F (0,e) = 1 := (coefficientTuple_cubicOfFieldTuple c e).trans hc
  refine ⟨F,e,v,?_,eone,fun b => (coefficientTuple_cubicOfFieldTuple c b).symm⟩
  intro h
  change F.val.coeff e.val = 1 at eone
  simpa [h] using eone

end
end FanoThreefolds.PanelB.CubicFamily
