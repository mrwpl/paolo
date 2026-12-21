import FanoThreefolds.PanelEQuarticFamilyTarget
import FanoThreefolds.CubicFiberFamilyFiber
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistSectionsCoeffAction
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.Constructions.GeneratingSectionsRestrict
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.UnitTuple
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.TwistChartLocality.ChartGamma
import StacksFrontier.AlgebraicGeometry.ProjMapTwistDegreeSection.Basic
import FanoThreefolds.CubicFiberParameterFrame
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Sections
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

section

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section

variable {k : Type u} [Field k]

private theorem coefficientArrow_base {K : Type u} [Field K] [Algebra k K] :
    coefficientScalarMap k K ≫ coefficientStructure k =
      coefficientStructure K ≫ scalarStructure k K := by
  have hz : (coefficientScalarHom k K).gradedZeroRingHom.comp
        (algebraMap k (coefficientGrading k 0)) =
      (algebraMap K (coefficientGrading K 0)).comp (algebraMap k K) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact MvPolynomial.map_C (algebraMap k K) a
  simp only [coefficientStructure,coefficientScalarMap,scalarStructure,Proj.map_toSpecZero_assoc,
    ← Spec.map_comp,← CommRingCat.ofHom_comp,Category.assoc,hz]

private theorem coefficientPoint_base (c : CoefficientIndex → k) (a : CoefficientIndex)
    (ha : c a ≠ 0) :
    Points.coefficientPoint k c a ha ≫ coefficientStructure k = 𝟙 _ := by
  have h : (Points.coefficientLineHom k c).gradedZeroRingHom.comp
      (algebraMap k (coefficientGrading k 0)) = algebraMap k (polyGrading k 0 0) := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    exact MvPolynomial.eval₂Hom_C _ _ _
  have tri : Proj.map (Points.coefficientLineHom k c)
      (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective k c a ha)) ≫
        coefficientStructure k = projToSpecCoeff k 0 := by
    simp only [coefficientStructure,projToSpecCoeff,Proj.map_toSpecZero_assoc,
      ← Spec.map_comp,← CommRingCat.ofHom_comp,Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap,h]
  simpa only [Points.coefficientPoint,Category.assoc,tri] using FanoThreefolds.PanelB.CubicFamily.Points.zeroSpacePoint_is_over_field k

@[reassoc] theorem parameterPoint_base {K : Type u} [Field K] [Algebra k K]
    (F : polyGrading K 4 4) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0) :
    parameterPoint k K F a ha ≫ coefficientStructure k = scalarStructure k K := by
  rw [parameterPoint,Category.assoc,coefficientArrow_base,← Category.assoc,
    coefficientPoint_base,Category.id_comp]

private def lineScale (a : kˣ) : polyGrading k 0 →+*ᵍ polyGrading k 0 where
  __ := MvPolynomial.eval₂Hom MvPolynomial.C (fun i => C (a : k) * X i)
  map_mem hp := (MvPolynomial.mem_homogeneousSubmodule _ _).2 (by
    have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp).aeval
      (fun i => C (a : k) * X i) (fun i => (MvPolynomial.isHomogeneous_X k i).C_mul (a : k))
    simpa using h)

private theorem lineScale_surj (a : kˣ) : Function.Surjective (lineScale a) := by
  intro f
  refine ⟨lineScale a⁻¹ f,?_⟩
  induction f using MvPolynomial.induction_on with
  | C r => simp [lineScale]
  | add p q x y => rw [map_add,map_add,x,y]
  | mul_X p i h =>
    rw [map_mul, map_mul, h]
    congr 1
    change (lineScale a) (MvPolynomial.eval₂Hom C (fun j => C (↑a⁻¹ : k) * X j) (X i)) = X i
    rw [eval₂Hom_X', map_mul]
    change MvPolynomial.eval₂Hom C _ (C (↑a⁻¹ : k)) * MvPolynomial.eval₂Hom C _ (X i) = X i
    rw [eval₂Hom_C, eval₂Hom_X', ← mul_assoc, ← C_mul]
    simp

private theorem lineScale_map_id (c : kˣ) :
    Proj.map (lineScale c) (Proj.irrelevant_le_map_of_surjective _ (lineScale_surj c)) = 𝟙 _ := by
  let e := (polynomialComparison k 0).iso
  have proj_eq : projToSpecCoeff k 0 = e.inv ≫
      (projectiveSpaceOver 0 (Spec (.of k)) ↘ Spec (.of k)) :=
    (Iso.eq_inv_comp e).2 (polynomialComparison k 0).toBase
  letI : IsIso (projToSpecCoeff k 0) := by rw [proj_eq]; infer_instance
  apply (cancel_mono (projToSpecCoeff k 0)).1
  have h : (lineScale c).gradedZeroRingHom.comp (algebraMap k (polyGrading k 0 0)) =
      algebraMap k (polyGrading k 0 0) := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    exact MvPolynomial.eval₂Hom_C _ _ _
  simp only [Category.id_comp,projToSpecCoeff,Proj.map_toSpecZero_assoc,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap,h]

/-- Both the chosen nonzero coordinate and the common unit factor disappear on the
actual scheme-valued coefficient point. -/
theorem coefficientPoint_rescale (a : kˣ) (c c' : CoefficientIndex → k)
    (equal : ∀ i, c' i = (a : k) * c i) (i j : CoefficientIndex)
    (hi : c i ≠ 0) (hj : c' j ≠ 0) :
    Points.coefficientPoint k c' j hj = Points.coefficientPoint k c i hi := by
  have hom : Points.coefficientLineHom k c' = (lineScale a).comp (Points.coefficientLineHom k c) := by
    apply GradedRingHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro r
      change Points.coefficientLineHom k c' (C r) = lineScale a (Points.coefficientLineHom k c (C r))
      simp [Points.coefficientLineHom, lineScale]
    · intro v
      change Points.coefficientLineHom k c' (X v) = lineScale a (Points.coefficientLineHom k c (X v))
      simp only [Points.coefficientLineHom, lineScale, GradedRingHom.coe_mk, eval₂Hom_X',
        map_mul, eval₂Hom_C, equal]
      ac_rfl
  have hcomp : Proj.map (Points.coefficientLineHom k c')
      (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective k c' j hj)) =
      Proj.map (Points.coefficientLineHom k c)
        (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective k c i hi)) := by
    simpa only [hom, lineScale_map_id, Category.id_comp] using
      (Proj.map_comp (Points.coefficientLineHom k c) (lineScale a)
        (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective k c i hi))
        (Proj.irrelevant_le_map_of_surjective _ (lineScale_surj a)))
  exact congrArg (fun t => Points.zeroSpacePoint k ≫ t) hcomp

theorem parameterPoint_rescale {K : Type u} [Field K] [Algebra k K]
    (P Q : polyGrading K 4 4) (a : Kˣ) (same : P.val = (a : K) • Q.val)
    (i j : CoefficientIndex) (hi : coefficientTuple K P i ≠ 0) (hj : coefficientTuple K Q j ≠ 0) :
    parameterPoint k K P i hi = parameterPoint k K Q j hj := by
  apply congrArg (· ≫ coefficientScalarMap k K)
  refine coefficientPoint_rescale a (coefficientTuple K Q) (coefficientTuple K P) ?_ j i hj hi
  intro v
  simp [coefficientTuple,same,MvPolynomial.coeff_smul,smul_eq_mul]

end
end FanoThreefolds.PanelE.QuarticFamily

end

section

open CategoryTheory AlgebraicGeometry MvPolynomial Stacks.ProjectiveSpace.Cohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section
variable {k : Type u} [Field k]

/-- A nonzero equation supplies an actual nonzero coordinate of its projective parameter. -/
theorem exists_nonzero_coefficient (F : polyGrading k 4 4) (hn : F.val ≠ 0) :
    ∃ a : CoefficientIndex, coefficientTuple k F a ≠ 0 := by
  classical
  obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr hn
  have h := mem_support_iff.mp hv
  refine ⟨(0,⟨v,?_⟩),h⟩
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_,Finset.subset_univ _⟩
  rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
  exact (mem_homogeneousSubmodule 4 F.val).mp F.property h

theorem quartic_monomial_expansion (F : polyGrading k 4 4) :
    (∑ e : Exponents, F.val.coeff e.val • quarticMonomial k e) = F := by
  classical
  have written := Stacks.UniversalForms.map_specialize_form (n:=4) (M:=1) (m:=4) k
    (fun _ => F.val) (fun _ => (mem_homogeneousSubmodule 4 F.val).mp F.property) 0
  apply Subtype.ext
  simpa [Stacks.UniversalForms.form,Stacks.UniversalForms.specialize,quarticMonomial,
    Submodule.coe_sum,MvPolynomial.smul_monomial] using written

/-- The degree-section comparison uses the scalar action through the original
structure map, including after extension of the coefficient field. -/
def quarticSectionsLinear (k : Type u) [Field k] :
    polyGrading k 4 4 →ₗ[k] globalSectionsOverField k (projToSpecCoeff k 4) (ambientQuarticLine k) where
  toFun F := degreeSection _ 4 F
  map_add' := degreeSection_add k 4 4
  map_smul' a F := by
    let P := ambientProjectiveSpace k
    let L := ambientQuarticLine k
    let act (b : Γ(P,⊤)) (v : Γ(L,⊤)) : Γ(L,⊤) := b • v
    change degreeSection _ 4 (a • F) = act (((Scheme.ΓSpecIso (.of k)).inv ≫
      (projToSpecCoeff k 4).appLE ⊤ ⊤ (by simp)).hom a) (degreeSection _ 4 F)
    rw [ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar]
    exact (degreeSection_smul k 4 4 a F).symm

end
end FanoThreefolds.PanelE.QuarticFamily

end

section

open CategoryTheory AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading mem_span_X_of_mem_homogeneousSubmodule)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

variable {k K : Type u} [Field k] [Field K]

/-- Form the quartic over the field of definition using all its monomial coefficients. -/
def quarticOfFieldTuple (c : Exponents → K) : polyGrading K 4 4 :=
  ∑ e : Exponents, c e • quarticMonomial K e

theorem coefficientTuple_quarticOfFieldTuple (c : Exponents → K) (e : Exponents) :
    coefficientTuple K (quarticOfFieldTuple c) (0,e) = c e := by
  classical
  simp only [coefficientTuple, quarticOfFieldTuple, Submodule.coe_sum, Submodule.coe_smul,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, quarticMonomial, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    have h : j.val ≠ e.val := fun eq => hj (Subtype.ext eq)
    simp [h, h.symm]
  · simp

/-- Every field-valued point of coefficient space belongs entirely to a standard chart. -/
theorem exists_coefficient_chart (q : Spec (.of K) ⟶ coefficientProjectiveSpace k) :
    ∃ e : Exponents,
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
    (e : Exponents) :
    Γ((Scheme.Modules.pullback q).obj (coefficientLine k), ⊤) :=
  pullbackGlobalSections q (coefficientLine k)
    (degreeSection (coefficientGrading k) 1 (coefficientLinearForm k e))

private theorem nonzero_of_unit_coefficient (F : polyGrading K 4 4) (a : CoefficientIndex)
    (one : coefficientTuple K F a = 1) : F.val ≠ 0 := by
  intro zero
  have hz : coefficientTuple K F a = 0 :=
    congrArg (fun P : MvPolynomial (Fin 5) K => P.coeff a.2.val) zero
  exact zero_ne_one (hz.symm.trans one)

/-- Normalize the pulled-back coefficient line at any field point. The resulting quartic
has a coefficient literally equal to one, and every coordinate section is its
corresponding scalar in the same trivialization. No closedness or algebraic closure
of the field point is required. -/
theorem exists_normalized_field_quartic (q : Spec (.of K) ⟶ coefficientProjectiveSpace k) :
    ∃ (F : polyGrading K 4 4) (e : Exponents)
      (v : (Scheme.Modules.pullback q).obj (coefficientLine k) ≅
        Stacks.Ample.unitModule (Spec (.of K))),
      F.val ≠ 0 ∧ coefficientTuple K F (0,e) = 1 ∧ ∀ b : Exponents,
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
  let c (b : Exponents) : K := (Scheme.ΓSpecIso (.of K)).hom.hom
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
  let F := quarticOfFieldTuple c
  have eone : coefficientTuple K F (0,e) = 1 := (coefficientTuple_quarticOfFieldTuple c e).trans hc
  exact ⟨F, e, v, nonzero_of_unit_coefficient F (0, e) eone, eone,
    fun b => (coefficientTuple_quarticOfFieldTuple c b).symm⟩

end
end FanoThreefolds.PanelE.QuarticFamily

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projToSpecCoeff_eq_projModelToSpec
  isPullback_projModelToSpec projModelTwistTransport)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section
variable (k K : Type u) [Field k] [Field K] [Algebra k K]

theorem ambient_map_cartesian : IsPullback (ambientScalarMap k K) (projToSpecCoeff K 4)
    (projToSpecCoeff k 4) (scalarStructure k K) :=
  FanoThreefolds.PanelB.CubicFamily.ambient_map_cartesian k K

def ambientFiberMap (p : Spec (.of K) ⟶ coefficientProjectiveSpace k)
    (base : p ≫ coefficientStructure k = scalarStructure k K) :
    ambientProjectiveSpace K ⟶ productScheme k :=
  pullback.lift (ambientScalarMap k K) (projToSpecCoeff K 4 ≫ p) (by
    rw [Category.assoc,base]
    exact (ambient_map_cartesian k K).w)

@[reassoc] theorem ambientFiberMap_first {p : Spec (.of K) ⟶ coefficientProjectiveSpace k}
    (base : p ≫ coefficientStructure k = scalarStructure k K) :
    ambientFiberMap k K p base ≫ firstProjection k = ambientScalarMap k K :=
  pullback.lift_fst _ _ _

@[reassoc] theorem ambientFiberMap_second {p : Spec (.of K) ⟶ coefficientProjectiveSpace k}
    (base : p ≫ coefficientStructure k = scalarStructure k K) :
    ambientFiberMap k K p base ≫ secondProjection k = projToSpecCoeff K 4 ≫ p :=
  pullback.lift_snd _ _ _

theorem ambientFiberMap_cartesian {p : Spec (.of K) ⟶ coefficientProjectiveSpace k}
    (base : p ≫ coefficientStructure k = scalarStructure k K) :
    IsPullback (ambientFiberMap k K p base) (projToSpecCoeff K 4) (secondProjection k) p := by
  apply IsPullback.of_right _ (ambientFiberMap_second k K base)
    (IsPullback.of_hasPullback (projToSpecCoeff k 4) (coefficientStructure k))
  rw [ambientFiberMap_first,base]
  exact ambient_map_cartesian k K

private theorem subscheme_cartesian_of_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) (J : X.IdealSheafData) (eqn : I.comap f = J) :
    ∃ g : J.subscheme ⟶ I.subscheme, IsPullback g J.subschemeι I.subschemeι f := by
  subst J
  let g := Scheme.IdealSheafData.subschemeMap _ _ f (I.le_map_comap f)
  have orig : IsPullback (I.comap f).subschemeι g f I.subschemeι :=
    IsPullback.of_iso_pullback ⟨by simp [g]⟩ (I.comapIso f)
      (I.comapIso_hom_fst f) (I.comapIso_hom_snd f)
  exact ⟨g, orig.flip⟩

set_option maxHeartbeats 600000 in
/-- For the actual quartic and its coefficient point over any extension, the single
specialization of the ideal gives the Cartesian family fiber and the original
polynomial polarization with its two structure triangles. -/
theorem hasQuarticFiber_of_specialization (F : polyGrading K 4 4) (a : CoefficientIndex)
    (ha : coefficientTuple K F a ≠ 0)
    (specializes : (universalIdeal k).comap
      (ambientFiberMap k K (parameterPoint k K F a ha) (parameterPoint_base F a ha)) = quarticAuxiliaryIdeal F) :
    HasQuarticFiber k K F a ha := by
  let p := parameterPoint k K F a ha
  have base : p ≫ coefficientStructure k = scalarStructure k K := parameterPoint_base F a ha
  let f := ambientFiberMap k K p base
  let I := universalIdeal k
  let J := quarticAuxiliaryIdeal F
  let j := J.subschemeι
  have eqn : I.comap f = J := specializes
  obtain ⟨g, sq⟩ := subscheme_cartesian_of_comap I f J eqn
  have ambient := ambientFiberMap_cartesian k K base
  refine ⟨base,g,sq.paste_vert ambient,?_,?_⟩
  · rw [← Category.assoc,sq.w,Category.assoc,ambientFiberMap_first]
  · have w : g ≫ I.subschemeι ≫ firstProjection k = j ≫ ambientScalarMap k K := by
      rw [← Category.assoc,sq.w,Category.assoc,ambientFiberMap_first]
    let O := twistingSheaf (polyGrading k 4) (1 : ℤ)
    have pol : (Scheme.Modules.pullback (ambientScalarMap k K)).obj O ≅
        twistingSheaf (polyGrading K 4) (1 : ℤ) :=
      projModelTwistTransport 4 (algebraMap k K) 1
    refine ⟨(Scheme.Modules.pullbackComp g (I.subschemeι ≫ firstProjection k)).app O ≪≫
      (Scheme.Modules.pullbackCongr w).app O ≪≫
      ((Scheme.Modules.pullbackComp j (ambientScalarMap k K)).app O).symm ≪≫
      (Scheme.Modules.pullback j).mapIso pol⟩
end
end FanoThreefolds.PanelE.QuarticFamily

end

section

open CategoryTheory AlgebraicGeometry MvPolynomial Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading mem_span_X_of_mem_homogeneousSubmodule)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveCohomology (projModelTwistTransport projModelTwistTransport_app_top_degreeSection)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily

noncomputable section

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The coefficient variables already cover after extension of the original field. -/
theorem coefficient_irrelevant_le_span_image_one :
    (HomogeneousIdeal.irrelevant (coefficientGrading K)).toIdeal ≤
      Ideal.span (coefficientScalarHom k K '' (coefficientGrading k 1 : Set _)) := by
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun d hd F hF => ?_
  refine Ideal.span_mono ?_ (mem_span_X_of_mem_homogeneousSubmodule hd hF)
  rintro _ ⟨i,rfl⟩
  exact ⟨X i, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X k i),
    MvPolynomial.map_X (algebraMap k K) i⟩

/-- Functorial transport of the actual tautological coefficient twist. -/
def coefficientScalarTwist (d : ℤ) :
    (Scheme.Modules.pullback (coefficientScalarMap k K)).obj (twistingSheaf (coefficientGrading k) d) ≅
      twistingSheaf (coefficientGrading K) d := by
  let ψ := coefficientScalarHom k K
  let hψ := coefficientScalar_irrelevant k K
  exact @asIso _ _ _ _ (Stacks.ProjTwistComparison.twistMap ψ hψ d)
    (Stacks.AlgebraicGeometry.TwistChartLocality.isIso_projTwistComparison
      (coefficientGrading k) (coefficientGrading K) ψ hψ d (coefficient_irrelevant_le_span_image_one k K))

theorem coefficientScalarTwist_coordinate (e : Exponents) :
    (coefficientScalarTwist k K 1).hom.app ⊤
      (pullbackGlobalSections (coefficientScalarMap k K) (coefficientLine k)
        (degreeSection _ 1 (coefficientLinearForm k e))) =
        degreeSection _ 1 (coefficientLinearForm K e) := by
  refine (congrArg ((coefficientScalarTwist k K 1).hom.app ⊤)
    (pullbackGlobalSections_eq_pullbackSectionTop (coefficientScalarMap k K) (coefficientLine k)
      (degreeSection _ 1 (coefficientLinearForm k e)))).trans ?_
  apply (Stacks.ProjTwistComparison.twistMap_degreeSection (coefficientScalarHom k K)
    (coefficientScalar_irrelevant k K) 1 (coefficientLinearForm k e)).trans
  apply congrArg (degreeSection (coefficientGrading K) 1)
  exact Subtype.ext (MvPolynomial.map_X _ _)

theorem ambient_quartic_monomial (e : Exponents) :
    (projModelTwistTransport 4 (algebraMap k K) 4).hom.app ⊤
      (pullbackGlobalSections (ambientScalarMap k K) (ambientQuarticLine k)
        (degreeSection _ 4 (quarticMonomial k e))) =
          degreeSection _ 4 (quarticMonomial K e) := by
  refine (congrArg ((projModelTwistTransport 4 (algebraMap k K) 4).hom.app ⊤)
    (pullbackGlobalSections_eq_pullbackSectionTop (ambientScalarMap k K) (ambientQuarticLine k)
      (degreeSection _ 4 (quarticMonomial k e)))).trans ?_
  apply (projModelTwistTransport_app_top_degreeSection 4 (algebraMap k K) 4 (quarticMonomial k e)).trans
  apply congrArg (degreeSection (polyGrading K 4) 4)
  apply Subtype.ext
  change MvPolynomial.map (algebraMap k K) (MvPolynomial.monomial e.val 1) =
    MvPolynomial.monomial e.val 1
  rw [MvPolynomial.map_monomial, map_one]

variable {K} in
def coefficientLineMap (c : CoefficientIndex → K) (a : CoefficientIndex) (ha : c a ≠ 0) :
    AlgebraicGeometry.Proj (polyGrading K 0) ⟶ coefficientProjectiveSpace K :=
  AlgebraicGeometry.Proj.map (Points.coefficientLineHom K c)
    (AlgebraicGeometry.Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective K c a ha))

variable {K} in
private theorem tuple_degree_one_cover (c : CoefficientIndex → K) (a : CoefficientIndex)
    (ha : c a ≠ 0) :
    (HomogeneousIdeal.irrelevant (polyGrading K 0)).toIdeal ≤
      Ideal.span (Points.coefficientLineHom K c '' (coefficientGrading K 1 : Set _)) := by
  refine (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun d hd F hF => ?_
  refine Ideal.span_mono ?_ (mem_span_X_of_mem_homogeneousSubmodule hd hF)
  rintro _ ⟨i, rfl⟩
  let x : polyGrading K 0 1 :=
    ⟨X i, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X K i)⟩
  obtain ⟨b, hb⟩ := Proj.gradedAddHom_surjective_of_surjective (Points.coefficientLineHom K c)
    (Points.coefficientLineHom_surjective K c a ha) 1 x
  exact ⟨b.val, b.property, congrArg Subtype.val hb⟩

variable {K} in
def tupleTwist (c : CoefficientIndex → K) (a : CoefficientIndex) (ha : c a ≠ 0) :
    (Scheme.Modules.pullback (coefficientLineMap c a ha)).obj (coefficientLine K) ≅
      twistingSheaf (polyGrading K 0) (1 : ℤ) := by
  let ψ := Points.coefficientLineHom K c
  let hψ := Proj.irrelevant_le_map_of_surjective ψ (Points.coefficientLineHom_surjective K c a ha)
  exact @asIso _ _ _ _ (Stacks.ProjTwistComparison.twistMap ψ hψ 1)
    (Stacks.AlgebraicGeometry.TwistChartLocality.isIso_projTwistComparison
      (coefficientGrading K) (polyGrading K 0) ψ hψ 1 (tuple_degree_one_cover c a ha))

set_option maxHeartbeats 800000 in
/-- On the parameter line the e-th section is literally the chosen coefficient
times the single linear variable. This works even when that coefficient vanishes. -/
theorem tupleTwist_coordinate (c : CoefficientIndex → K) (a : CoefficientIndex) (ha : c a ≠ 0)
    (e : Exponents) :
    (tupleTwist c a ha).hom.app ⊤
      (pullbackGlobalSections (coefficientLineMap c a ha) (coefficientLine K)
        (degreeSection _ 1 (coefficientLinearForm K e))) =
      degreeSection (polyGrading K 0) 1
        (c (0,e) • ⟨X 0, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X K 0)⟩) := by
  refine (congrArg ((tupleTwist c a ha).hom.app ⊤)
    (pullbackGlobalSections_eq_pullbackSectionTop (coefficientLineMap c a ha) (coefficientLine K)
      (degreeSection _ 1 (coefficientLinearForm K e)))).trans ?_
  apply (Stacks.ProjTwistComparison.twistMap_degreeSection (Points.coefficientLineHom K c)
    (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective K c a ha))
    1 (coefficientLinearForm K e)).trans
  apply congrArg (degreeSection (polyGrading K 0) 1)
  apply Subtype.ext
  change MvPolynomial.eval₂Hom C (fun j => C (c j) * X (0 : Fin 1)) (X (0,e)) =
    c (0,e) • X (0 : Fin 1)
  rw [eval₂Hom_X', MvPolynomial.smul_eq_C_mul]

end
end FanoThreefolds.PanelE.QuarticFamily

end

end

section

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section
variable (k : Type u) [Field k]

instance universalInclusion_isClosedImmersion : IsClosedImmersion (universalInclusion k) :=
  inferInstance

instance secondProjection_isProper : IsProper (secondProjection k) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  infer_instance

instance universalProjection_isProper : IsProper (universalProjection k) := by
  unfold universalProjection
  infer_instance

instance secondProjection_isSmooth : Smooth (secondProjection k) := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 4
  infer_instance

/-- Both maps to the original Spec k agree, before any geometric property is proved. -/
theorem universalProjection_is_over_original_field :
    universalProjection k ≫ coefficientStructure k =
      universalInclusion k ≫ firstProjection k ≫ projToSpecCoeff k 4 := by
  unfold universalProjection
  rw [Category.assoc, ← pullback.condition]

instance coefficientStructure_locallyOfFiniteType : LocallyOfFiniteType (coefficientStructure k) := by
  haveI : Algebra.FiniteType k ↥(coefficientGrading k 0) :=
    MvPolynomial.finiteType_homogeneousSubmodule_zero CoefficientIndex k
  unfold coefficientStructure
  infer_instance

instance coefficientProjectiveSpace_isLocallyNoetherian :
    IsLocallyNoetherian (coefficientProjectiveSpace k) :=
  LocallyOfFiniteType.isLocallyNoetherian (coefficientStructure k)

instance universalProjection_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (universalProjection k) := by infer_instance

/-- The complement of the proper image of the relative nonsmooth locus. -/
def fullSmoothParameterOpen : (coefficientProjectiveSpace k).Opens :=
  ⟨((universalProjection k) ''
      (((universalProjection k).smoothLocus : Set (universalScheme k))ᶜ))ᶜ,
    ((universalProjection k).isClosedMap _
      (universalProjection k).smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_fullSmoothParameterOpen_iff (a : coefficientProjectiveSpace k) :
    a ∈ fullSmoothParameterOpen k ↔
      ∀ x : universalScheme k, universalProjection k x = a →
        x ∈ (universalProjection k).smoothLocus := by
  change a ∉ (universalProjection k) ''
    (((universalProjection k).smoothLocus : Set (universalScheme k))ᶜ) ↔ _
  constructor
  · intro ha x hx
    by_contra hn
    exact ha ⟨x, hn, hx⟩
  · intro ha ⟨x, hx, hxa⟩
    exact hx (ha x hxa)

/-- The morphism of schemes over this explicitly constructed open is genuinely smooth.
This uses flatness of the open immersion in the base-change theorem, not unproved global
flatness of the hypersurface family. -/
theorem smooth_over_fullSmoothParameterOpen :
    Smooth (universalProjection k ∣_ fullSmoothParameterOpen k) := by
  have hs := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (isPullback_morphismRestrict (universalProjection k) (fullSmoothParameterOpen k)).flip
    (Or.inr (inferInstance : Flat (fullSmoothParameterOpen k).ι))
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, hs]
  apply top_le_iff.mp
  intro x _
  change x.1 ∈ (universalProjection k).smoothLocus
  exact (mem_fullSmoothParameterOpen_iff k (universalProjection k x.1)).1 x.2 x.1 rfl


/-- At a point valued in an extension field, the proper-family open tests all
points of the actual fibre. The flatness hypothesis is on the family morphism;
the parameter point itself may be ramified or nonflat. -/
theorem mem_parameter_open_iff_smooth_fiber
    [Flat (universalProjection k)] {K : Type u} [Field K]
    (p : Spec (.of K) ⟶ coefficientProjectiveSpace k) {T : Scheme.{u}}
    (f : T ⟶ universalScheme k) (s : T ⟶ Spec (.of K)) [LocallyOfFinitePresentation s]
    (sq : IsPullback f s (universalProjection k) p) :
    p (IsLocalRing.closedPoint K) ∈ fullSmoothParameterOpen k ↔ Smooth s := by
  rw [mem_fullSmoothParameterOpen_iff,← Scheme.Hom.smoothLocus_eq_top_iff]
  have loc := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq
    (Or.inl (inferInstance : Flat (universalProjection k)))
  constructor
  · intro h
    rw [loc]
    apply top_le_iff.mp
    intro z _
    apply h
    have q := congrArg (fun m : T ⟶ coefficientProjectiveSpace k => m z) sq.w
    simpa only [Scheme.Hom.comp_apply,Subsingleton.elim (s z) (IsLocalRing.closedPoint K)] using q
  · intro h x hx
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint K) hx
    rw [← hz]
    change z ∈ f ⁻¹ᵁ (universalProjection k).smoothLocus
    simp [←loc,h]
end
end FanoThreefolds.PanelE.QuarticFamily

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section

variable (k : Type u) [Field k]

private theorem cartier_comap_of_iso {X Y Z : Scheme.{u}} (I : Z.IdealSheafData)
    (e : X ≅ Y) (f : Y ⟶ Z) (g : X ⟶ Z) (w : e.hom ≫ f = g)
    (J : Y.IdealSheafData) (hJ : I.comap f = J) (h : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g) := by
  rw [← w, I.comap_comp e.hom f, hJ]
  exact Stacks.Divisors.isPullbackDefined_of_flat e.hom J h

/-- A literal nonzero quartic cut on the standard projective space over the
residue field yields an effective Cartier divisor on the actual ambient fibre. -/
theorem residueFiber_cartier_of_nonzero_quartic
    (a : coefficientProjectiveSpace k)
    (f : ambientProjectiveSpace ((coefficientProjectiveSpace k).residueField a) ⟶
      productScheme k)
    (sq : IsPullback f (projToSpecCoeff ((coefficientProjectiveSpace k).residueField a) 4)
      (secondProjection k) ((coefficientProjectiveSpace k).fromSpecResidueField a))
    (F : polyGrading ((coefficientProjectiveSpace k).residueField a) 4 4)
    (nonzero : F.val ≠ 0)
    (eqn : (universalIdeal k).comap f = quarticAuxiliaryIdeal F) :
    Stacks.Divisors.IsEffectiveCartierDivisor
      ((universalIdeal k).comap ((secondProjection k).fiberι a)) := by
  exact cartier_comap_of_iso (universalIdeal k) sq.isoPullback.symm f
    ((secondProjection k).fiberι a) sq.isoPullback_inv_fst (quarticAuxiliaryIdeal F) eqn
    (FanoThreefolds.quarticAuxiliary_cartier F nonzero)

/-- The quantifier includes the canonical point over the residue field of
every scheme point of the polynomial coefficient projective space. -/
abbrev HasNonzeroQuarticSpecializations : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K]
    (p : Spec (.of K) ⟶ coefficientProjectiveSpace k)
    (base : p ≫ coefficientStructure k = scalarStructure k K),
    ∃ F : polyGrading K 4 4, F.val ≠ 0 ∧
      (universalIdeal k).comap (ambientFiberMap k K p base) = quarticAuxiliaryIdeal F

/-- A nonzero quartic on every coefficient field point makes the entire incidence
divisor relative effective Cartier, including over nonclosed parameter points. -/
theorem universalIdeal_relativeCartier_of_specializations
    (specializes : HasNonzeroQuarticSpecializations k) :
    Stacks.Divisors.IsRelativeEffectiveCartierDivisor (secondProjection k) (universalIdeal k) := by
  refine Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres
    (secondProjection k) (universalIdeal k) (universalIdeal_isLocallyPrincipal k) ?_
  intro a
  let K : Type u := (coefficientProjectiveSpace k).residueField a
  let p : Spec (.of K) ⟶ coefficientProjectiveSpace k :=
    (coefficientProjectiveSpace k).fromSpecResidueField a
  let g : CommRingCat.of k ⟶ CommRingCat.of K :=
    Spec.preimage (p ≫ coefficientStructure k)
  letI : Algebra k K := g.hom.toAlgebra
  have base : p ≫ coefficientStructure k = scalarStructure k K := by
    change p ≫ coefficientStructure k = Spec.map g
    exact (Spec.map_preimage _).symm
  obtain ⟨F, nonzero, eqn⟩ := specializes K p base
  exact residueFiber_cartier_of_nonzero_quartic k a (ambientFiberMap k K p base)
    (ambientFiberMap_cartesian k K base) F nonzero eqn

end
end FanoThreefolds.PanelE.QuarticFamily

end

section

open FanoThreefolds.PanelB.CubicFamily (zeroLineFrame zeroLineFrame_inv_coordinate)
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveCohomology (projModelTwistTransport)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

private def composePullback {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) {r : A ⟶ C}
    (w : f ≫ g = r) (M : C.Modules) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ≅
      (Scheme.Modules.pullback r).obj M :=
  (Scheme.Modules.pullbackComp f g).app M ≪≫ (Scheme.Modules.pullbackCongr w).app M

private theorem composePullback_section {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    {r : A ⟶ C} (w : f ≫ g = r) (M : C.Modules) (a : Γ(M,⊤)) :
    (composePullback f g w M).hom.app ⊤ (pullbackGlobalSections f _ (pullbackGlobalSections g M a)) =
      pullbackGlobalSections r M a := by
  subst r
  exact ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom f g M) a

private theorem mappedPullback_section {A B : Scheme.{u}} (f : A ⟶ B) {M N : B.Modules}
    (t : M ≅ N) (a : Γ(M,⊤)) :
    ((Scheme.Modules.pullback f).mapIso t).hom.app ⊤ (pullbackGlobalSections f M a) =
      pullbackGlobalSections f N (t.hom.app ⊤ a) :=
  (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality f t.hom a).symm

private theorem pullbackComp_inv_section {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C)
    (L : C.Modules) (t : Γ(L,⊤)) :
    ((Scheme.Modules.pullbackComp g h).app L).inv.app ⊤ (pullbackGlobalSections (g ≫ h) L t) =
      pullbackGlobalSections g _ (pullbackGlobalSections h L t) := by
  rw [← ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom g h L) t]
  exact congrArg (fun m : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj L) ⟶ _ =>
    m.app ⊤ (pullbackGlobalSections g _ (pullbackGlobalSections h L t))) ((Scheme.Modules.pullbackComp g h).app L).hom_inv_id

private theorem trans_section {X : Scheme.{u}} {A B C : X.Modules} (i : A ≅ B) (j : B ≅ C)
    {a : Γ(A,⊤)} {b : Γ(B,⊤)} {c : Γ(C,⊤)}
    (hi : i.hom.app ⊤ a = b) (hj : j.hom.app ⊤ b = c) :
    (i ≪≫ j).hom.app ⊤ a = c :=
  (congrArg (j.hom.app ⊤) hi).trans hj

private theorem mapped_section_of_eq {X Y : Scheme.{u}} (m : X ⟶ Y) {A B : Y.Modules}
    (i : A ≅ B) {a : Γ(A,⊤)} {b : Γ(B,⊤)} (hi : i.hom.app ⊤ a = b) :
    ((Scheme.Modules.pullback m).mapIso i).hom.app ⊤ (pullbackGlobalSections m A a) =
      pullbackGlobalSections m B b :=
  (mappedPullback_section m i a).trans (congrArg (pullbackGlobalSections m B) hi)

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
variable {p : Spec (.of K) ⟶ coefficientProjectiveSpace k}
variable (base : p ≫ coefficientStructure k = scalarStructure k K)

local notation "W" => ambientProjectiveSpace K
local notation "G" => projToSpecCoeff K 4
local notation "f" => ambientFiberMap k K p base

def ambientFactor :
    (Scheme.Modules.pullback f).obj (pulledAmbientLine k) ≅ ambientQuarticLine K :=
  composePullback f (firstProjection k) (ambientFiberMap_first k K base) _ ≪≫
    projModelTwistTransport 4 (algebraMap k K) 4

theorem ambientFactor_monomial (e : Exponents) :
    (ambientFactor k K base).hom.app ⊤
      (pullbackGlobalSections f _ (pullbackGlobalSections (firstProjection k) _
        (degreeSection _ 4 (quarticMonomial k e)))) =
      degreeSection _ 4 (quarticMonomial K e) := by
  exact trans_section _ _ (composePullback_section f (firstProjection k)
    (ambientFiberMap_first k K base) (ambientQuarticLine k) (degreeSection _ 4 (quarticMonomial k e)))
    (ambient_quartic_monomial k K e)

variable (v : (Scheme.Modules.pullback p).obj (coefficientLine k) ≅ Stacks.Ample.unitModule (Spec (.of K)))

def coefficientFactor :
    (Scheme.Modules.pullback f).obj (pulledCoefficientLine k) ≅ Stacks.Ample.unitModule W :=
  composePullback f (secondProjection k) (ambientFiberMap_second k K base) _ ≪≫
    ((Scheme.Modules.pullbackComp G p).app _).symm ≪≫
    (Scheme.Modules.pullback G).mapIso v ≪≫ Scheme.Modules.pullbackUnitIso G

theorem coefficientFactor_value (e : Exponents) (c : K)
    (value : (Scheme.ΓSpecIso (.of K)).hom.hom
        (show Γ(Spec (.of K),⊤) from v.hom.app ⊤ (fieldCoefficientSection p e)) = c) :
    (coefficientFactor k K base v).hom.app ⊤
      (pullbackGlobalSections f _ (pullbackGlobalSections (secondProjection k) _
        (degreeSection _ 1 (coefficientLinearForm k e)))) =
      (show Γ(Stacks.Ample.unitModule W,⊤) from coeffScalar K 4 c) := by
  let t : Γ(coefficientLine k,⊤) := degreeSection _ 1 (coefficientLinearForm k e)
  let b : Γ(Spec (.of K),⊤) := v.hom.app ⊤ (fieldCoefficientSection p e)
  have bval : b = (Scheme.ΓSpecIso (.of K)).inv.hom c := by
    rw [← value]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id b).symm
  refine trans_section _ _ (composePullback_section f (secondProjection k)
    (ambientFiberMap_second k K base) (coefficientLine k) t) ?_
  refine trans_section _ _ (pullbackComp_inv_section G p (coefficientLine k) t) ?_
  refine trans_section _ _ (mapped_section_of_eq G v bval) ?_
  exact (Stacks.ClosedSubscheme.pullbackUnitIso_hom_app_pullbackSect G ⊤ ⊤ (by simp)
    ((Scheme.ΓSpecIso (.of K)).inv.hom c)).trans
    (DFunLike.congr_fun (ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar K 4) c)

private def tensorFrame {X Y : Scheme.{u}} (m : X ⟶ Y) (A B : Y.Modules) (L : X.Modules)
    (i : (Scheme.Modules.pullback m).obj A ≅ L)
    (j : (Scheme.Modules.pullback m).obj B ≅ Scheme.unitModule X) :
    (Scheme.Modules.pullback m).obj (Scheme.Modules.tensorObj A B) ≅ L :=
  Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso m A B ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductIso X.presheaf X.ringCatSheaf.property i j ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf X.ringCatSheaf.property L

private theorem tensorFrame_section {X Y : Scheme.{u}} (m : X ⟶ Y) (A B : Y.Modules) (L : X.Modules)
    (i : (Scheme.Modules.pullback m).obj A ≅ L)
    (j : (Scheme.Modules.pullback m).obj B ≅ Scheme.unitModule X)
    (a : Γ(A,⊤)) (b : Γ(B,⊤)) (x : Γ(L,⊤)) (r : Γ(X,⊤))
    (hx : i.hom.app ⊤ (pullbackGlobalSections m A a) = x)
    (hr : j.hom.app ⊤ (pullbackGlobalSections m B b) = (show Γ(Scheme.unitModule X,⊤) from r)) :
    (tensorFrame m A B L i j).hom.app ⊤ (pullbackGlobalSections m (Scheme.Modules.tensorObj A B)
      (Stacks.SheafOfModules.tensorSectionsAt Y.presheaf Y.ringCatSheaf.property (op ⊤) A B a b)) =
      r • x := by
  let O := Scheme.unitModule X
  let product (v : Γ(L,⊤)) (s : Γ(O,⊤)) : Γ(Scheme.Modules.tensorObj L O,⊤) :=
    Stacks.SheafOfModules.tensorSectionsAt X.presheaf X.ringCatSheaf.property (op ⊤) L O v s
  let one : Γ(O,⊤) := (1 : Γ(X,⊤))
  have scaled : r • one = (show Γ(O,⊤) from r) := mul_one r
  have scalar : product x (show Γ(O,⊤) from r) = r • product x one := by
    have h := Stacks.SectionProduct.tensorSectionsAt_smul_smul L O (1 : Γ(X,⊤)) r x one
    change product ((1 : Γ(X,⊤)) • x) (r • one) = (1 * r) • product x one at h
    simpa only [one_smul, scaled, one_mul] using h
  let unitor : Scheme.Modules.tensorObj L O ≅ L :=
    Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf X.ringCatSheaf.property L
  have unit : unitor.hom.app ⊤ (product x one) = x :=
    Stacks.SheafOfModules.tensorSections_rightUnitorAt X.presheaf X.ringCatSheaf.property (op ⊤) L x
  refine trans_section _ _ (Stacks.PullbackTensorIso.pullbackGlobalSections_tensorSectionsAt m A B a b) ?_
  refine trans_section _ unitor ((Stacks.SheafOfModules.tensorSections_tensorProductIsoAt
    X.presheaf X.ringCatSheaf.property (op ⊤) _ _ _ _ i j
    (pullbackGlobalSections m A a) (pullbackGlobalSections m B b)).trans (congrArg₂ product hx hr)) ?_
  exact (congrArg (unitor.hom.app ⊤) scalar).trans
    ((Scheme.Modules.Hom.app_smul unitor.hom r (product x one)).trans (congrArg (r • ·) unit))

/-- Trivializing the coefficient factor identifies the pullback of the universal
line with the genuine quartic twist on the original ambient space over K. -/
def specializedLine : (Scheme.Modules.pullback f).obj (universalLine k) ≅ ambientQuarticLine K :=
  tensorFrame f (pulledAmbientLine k) (pulledCoefficientLine k) (ambientQuarticLine K)
    (ambientFactor k K base) (coefficientFactor k K base v)

/-- In a chosen trivialization, each tensor summand specializes to its scalar
coefficient times the indicated ambient monomial. -/
theorem specializedTerm (e : Exponents) (c : K)
    (value : (Scheme.ΓSpecIso (.of K)).hom.hom
        (show Γ(Spec (.of K),⊤) from v.hom.app ⊤ (fieldCoefficientSection p e)) = c) :
    let A := pulledAmbientLine k
    let B := pulledCoefficientLine k
    let a := pullbackGlobalSections (firstProjection k) (ambientQuarticLine k) (degreeSection _ 4 (quarticMonomial k e))
    let b := pullbackGlobalSections (secondProjection k) (coefficientLine k) (degreeSection _ 1 (coefficientLinearForm k e))
    let ab := Stacks.SheafOfModules.tensorSectionsAt (productScheme k).presheaf
      (productScheme k).ringCatSheaf.property (op ⊤) A B a b
    (specializedLine k K base v).hom.app ⊤ (pullbackGlobalSections f (universalLine k) ab) =
      degreeSection (polyGrading K 4) 4 (c • quarticMonomial K e) := by
  intro A B a b ab
  exact (tensorFrame_section f A B (ambientQuarticLine K) (ambientFactor k K base)
    (coefficientFactor k K base v) a b (degreeSection _ 4 (quarticMonomial K e))
    (coeffScalar K 4 c) (ambientFactor_monomial k K base e) (coefficientFactor_value k K base v e c value)).trans
    (degreeSection_smul K 4 4 c (quarticMonomial K e))

/-- The fibre of the universal ideal is the actual ideal of the reconstructed
homogeneous quartic. This is an equality of ideals on P⁴ over K. -/
theorem universalIdeal_specializes_in_frame (F : polyGrading K 4 4)
    (values : ∀ e : Exponents, (Scheme.ΓSpecIso (.of K)).hom.hom
        (show Γ(Spec (.of K),⊤) from v.hom.app ⊤ (fieldCoefficientSection p e)) = coefficientTuple K F (0,e)) :
    (universalIdeal k).comap f = quarticAuxiliaryIdeal F := by
  let t := specializedLine k K base v
  have sectionEq : t.hom.app ⊤ (pullbackGlobalSections f (universalLine k) (universalSection k)) =
      degreeSection (polyGrading K 4) 4 F := by
    let term (e : Exponents) : Γ(universalLine k,⊤) :=
      Stacks.SheafOfModules.tensorSectionsAt (productScheme k).presheaf
        (productScheme k).ringCatSheaf.property (op ⊤) (pulledAmbientLine k) (pulledCoefficientLine k)
        (pullbackGlobalSections (firstProjection k) (ambientQuarticLine k) (degreeSection _ 4 (quarticMonomial k e)))
        (pullbackGlobalSections (secondProjection k) (coefficientLine k) (degreeSection _ 1 (coefficientLinearForm k e)))
    let specialize := (pullbackGlobalSections f (universalLine k) ≫ t.hom.app ⊤).hom
    let summand (e : Exponents) := F.val.coeff e.val • quarticMonomial K e
    let sections : polyGrading K 4 4 →+ Γ(ambientQuarticLine K,⊤) := (quarticSectionsLinear K).toAddMonoidHom
    have onTerm (e : Exponents) : specialize (term e) = sections (summand e) :=
      specializedTerm k K base v e _ (values e)
    have onSum : (∑ e, specialize (term e)) = ∑ e, sections (summand e) :=
      Finset.sum_congr rfl fun e _ => onTerm e
    exact (map_sum specialize term Finset.univ).trans (onSum.trans
      ((map_sum sections summand Finset.univ).symm.trans (congrArg sections (quartic_monomial_expansion F))))
  letI : Stacks.Ample.IsInvertibleModule W ((Scheme.Modules.pullback f).obj (universalLine k)) :=
    Stacks.Divisors.pullback_isInvertible f (universalLine k)
  letI : Stacks.Ample.IsInvertibleModule W (ambientQuarticLine K) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading K 4) 4
  exact (Stacks.Divisors.zeroScheme_pullback f (universalLine k) (universalSection k)).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso t (pullbackGlobalSections f (universalLine k)
      (universalSection k))).symm.trans (congrArg (zeroScheme W (ambientQuarticLine K)) sectionEq))

/-- The residue-field polynomial is nonzero at a normalized coefficient. -/
theorem everyFieldSpecialization : HasNonzeroQuarticSpecializations k := by
  intro E _ _ q overField
  obtain ⟨F,e,w,nonzero,_,coords⟩ := exists_normalized_field_quartic q
  exact ⟨F,nonzero,universalIdeal_specializes_in_frame k E overField w F coords⟩

theorem universalRelativeCartier :
    Stacks.Divisors.IsRelativeEffectiveCartierDivisor (secondProjection k) (universalIdeal k) :=
  universalIdeal_relativeCartier_of_specializations k (everyFieldSpecialization k)

theorem universalProjection_flat : Flat (universalProjection k) :=
  (universalRelativeCartier k).2

variable (F : polyGrading K 4 4) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0)
local notation "qF" => parameterPoint k K F a ha
local notation "z" => Points.zeroSpacePoint K
local notation "g" => coefficientLineMap (coefficientTuple K F) a ha
local notation "h" => coefficientScalarMap k K

def prescribedCoefficientFrame : (Scheme.Modules.pullback qF).obj (coefficientLine k) ≅
    Stacks.Ample.unitModule (Spec (.of K)) :=
  ((Scheme.Modules.pullbackComp (z ≫ g) h).app _).symm ≪≫
    (Scheme.Modules.pullback (z ≫ g)).mapIso (coefficientScalarTwist k K 1) ≪≫
    ((Scheme.Modules.pullbackComp z g).app _).symm ≪≫
    (Scheme.Modules.pullback z).mapIso (tupleTwist (coefficientTuple K F) a ha) ≪≫
    (Scheme.Modules.pullback z).mapIso (zeroLineFrame K).symm ≪≫ Scheme.Modules.pullbackUnitIso z

theorem prescribedCoefficientFrame_coordinate (e : Exponents) :
    (Scheme.ΓSpecIso (.of K)).hom.hom
      (show Γ(Spec (.of K),⊤) from
        (prescribedCoefficientFrame k K F a ha).hom.app ⊤ (fieldCoefficientSection qF e)) =
      coefficientTuple K F (0,e) := by
  let c := coefficientTuple K F (0,e)
  let t : Γ(coefficientLine k,⊤) := degreeSection _ 1 (coefficientLinearForm k e)
  have scalar : (z).appLE ⊤ ⊤ (by simp) (coeffScalar K 0 c) = (Scheme.ΓSpecIso (.of K)).inv.hom c := by
    have hz : (z).appTop = (z).appLE ⊤ ⊤ (by simp) := Scheme.Hom.app_eq_appLE _
    have hcomp : (projToSpecCoeff K 0).appTop ≫ (z).appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, FanoThreefolds.PanelB.CubicFamily.Points.zeroSpacePoint_is_over_field, Scheme.Hom.id_appTop]
    exact (congrArg (fun m : Γ(AlgebraicGeometry.Proj (polyGrading K 0),⊤) ⟶ Γ(Spec (.of K),⊤) =>
      m (coeffScalar K 0 c)) hz.symm).trans
      (ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of K)).inv.hom c))
  have coord : (prescribedCoefficientFrame k K F a ha).hom.app ⊤ (fieldCoefficientSection qF e) =
      (show Γ(Stacks.Ample.unitModule (Spec (.of K)),⊤) from (Scheme.ΓSpecIso (.of K)).inv.hom c) := by
    refine trans_section _ _ (pullbackComp_inv_section (z ≫ g) h (coefficientLine k) t) ?_
    refine trans_section _ _ (mapped_section_of_eq (z ≫ g) (coefficientScalarTwist k K 1)
      (coefficientScalarTwist_coordinate k K e)) ?_
    refine trans_section _ _ (pullbackComp_inv_section z g (coefficientLine K)
      (degreeSection _ 1 (coefficientLinearForm K e))) ?_
    refine trans_section _ _ (mapped_section_of_eq z (tupleTwist (coefficientTuple K F) a ha)
      (tupleTwist_coordinate K (coefficientTuple K F) a ha e)) ?_
    refine trans_section _ _ (mapped_section_of_eq z (zeroLineFrame K).symm (zeroLineFrame_inv_coordinate K c)) ?_
    exact (Stacks.ClosedSubscheme.pullbackUnitIso_hom_app_pullbackSect z ⊤ ⊤ (by simp)
      (show Γ(Scheme.unitModule (AlgebraicGeometry.Proj (polyGrading K 0)),⊤) from coeffScalar K 0 c)).trans scalar
  exact (congrArg (Scheme.ΓSpecIso (.of K)).hom.hom coord).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id c)

/-- Over its specified coefficient point, the actual universal subscheme is cut
out by the original polynomial, including its ideal and section multiplicities. -/
theorem prescribedPolynomialFiber : HasQuarticFiber k K F a ha := by
  apply hasQuarticFiber_of_specialization
  exact universalIdeal_specializes_in_frame k K (parameterPoint_base F a ha)
    (prescribedCoefficientFrame k K F a ha) F (prescribedCoefficientFrame_coordinate k K F a ha)

end
end FanoThreefolds.PanelE.QuarticFamily

end

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.QuarticFamily
noncomputable section
variable (k : Type u) [Field k]

/-- The relative Cartier quartic in the relative projective four-space has
equidimensional three-dimensional fibres at all parameters it meets. -/
theorem universalProjection_relativeDimension :
    RelativeDimension (universalProjection k) 3 := by
  let p := secondProjection k
  letI : SmoothOfRelativeDimension 4 (projToSpecCoeff k 4) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 4
  letI : SmoothOfRelativeDimension 4 p :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 4).of_isPullback
      (IsPullback.of_hasPullback (projToSpecCoeff k 4) (coefficientStructure k)) inferInstance
  letI : Smooth p := SmoothOfRelativeDimension.smooth 4 p
  have hp : RelativeDimension p 4 :=
    relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp) fun x =>
      fiberDimensionAt_eq_of_smoothOfRelativeDimension p 4 x
  exact relativeDimension_of_isRelativeEffectiveCartierDivisor p 3 hp
    (universalIdeal k) (universalRelativeCartier k)

theorem smoothDimension_over_fullSmoothParameterOpen :
    SmoothOfRelativeDimension 3 (universalProjection k ∣_ fullSmoothParameterOpen k) := by
  let f := universalProjection k
  let U := fullSmoothParameterOpen k
  letI : Smooth (f ∣_ U) := smooth_over_fullSmoothParameterOpen k
  apply Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq (f ∣_ U) 3
  intro z
  rw [fiberDimensionAt_eq_of_open_square (f ⁻¹ᵁ U).ι f (f ∣_ U) U.ι
    (morphismRestrict_ι f U).symm z]
  exact topologicalKrullDimAt_fiber_eq_of_relativeDimension f ⊤ 3
    (RelativeDimension.comp_isOpenImmersion (⊤ : (universalScheme k).Opens).ι f
      (universalProjection_relativeDimension k)) _ trivial

variable {K : Type u} [Field K] [Algebra k K]

theorem parameter_mem_smooth_iff (F : polyGrading K 4 4) (a : CoefficientIndex)
    (ha : coefficientTuple K F a ≠ 0) :
    parameterPoint k K F a ha (IsLocalRing.closedPoint K) ∈ fullSmoothParameterOpen k ↔
      Smooth ((quarticAuxiliaryIdeal F).subschemeι ≫ projToSpecCoeff K 4) := by
  letI : Flat (universalProjection k) := universalProjection_flat k
  obtain ⟨_, m, sq, _, _⟩ := prescribedPolynomialFiber k K F a ha
  have : LocallyOfFinitePresentation ((quarticAuxiliaryIdeal F).subschemeι ≫ projToSpecCoeff K 4) :=
    locallyOfFinitePresentation_isStableUnderBaseChange.of_isPullback sq
      (universalProjection_locallyOfFinitePresentation k)
  exact mem_parameter_open_iff_smooth_fiber k _ m _ sq

theorem invariants_of_parameter_mem [CharZero k] [IsAlgClosed K]
    (F : polyGrading K 4 4) (hF : F.val ≠ 0) (a : CoefficientIndex)
    (ha : coefficientTuple K F a ≠ 0)
    (h : parameterPoint k K F a ha (IsLocalRing.closedPoint K) ∈ fullSmoothParameterOpen k) :
    QuarticThreefoldConclusion (quarticAuxiliaryIdeal F).subschemeι := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  exact smoothQuarticThreefoldStatement_proved K _ (quarticAuxiliaryIdeal F).subschemeι
    F hF (Scheme.IdealSheafData.ker_subschemeι _) ((parameter_mem_smooth_iff k F a ha).mp h)

/-- The five-variable homogeneous quartics have seventy monomials. -/
theorem quarticCoefficient_count : Fintype.card CoefficientIndex = 70 := by
  classical
  change Fintype.card (Fin 1 × ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 5)) 4)) = 70
  rw [Fintype.card_prod, Fintype.card_fin, one_mul, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin] <;> decide

/-- In projective coefficient space the Fermat point belongs to the full proper
smooth-family open. Each geometric equation fibre has the intrinsic invariants
of the quartic hypersurface with its given embedding. -/
theorem quarticParameterFamilyStatement_proved : QuarticParameterFamilyStatement.{u} := by
  refine ⟨quarticCoefficient_count, ?_⟩
  intro k _ _ _
  refine ⟨fullSmoothParameterOpen k, ?_, smoothDimension_over_fullSmoothParameterOpen k,
    inferInstance, ?_⟩
  · obtain ⟨ne, smooth⟩ := fermatQuarticEquation_smooth k
    obtain ⟨a, ha⟩ := exists_nonzero_coefficient (fermatQuarticEquation k) ne
    exact ⟨a, ha, (parameter_mem_smooth_iff k _ a ha).mpr smooth⟩
  · intro K _ _ F nonzero
    refine ⟨exists_nonzero_coefficient F nonzero, ?_⟩
    intro a ha
    refine ⟨prescribedPolynomialFiber k K F a ha, parameter_mem_smooth_iff k F a ha,
      ?_, ?_⟩
    · intro _ mem
      exact invariants_of_parameter_mem k F nonzero a ha mem
    · intro G b hb c same
      exact parameterPoint_rescale (k := k) G F c same b a hb ha

end
end FanoThreefolds.PanelE.QuarticFamily

end
