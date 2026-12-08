import FanoThreefolds.PanelEGenusTwoFamilyTarget
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
import FanoThreefolds.PanelEGenusTwoSexticConstruction
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.OpenImmersion

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.SexticParameters
noncomputable section

theorem card_index : Fintype.card Index = 84 := by
  classical
  change Fintype.card ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 4)) 6) = 84
  rw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin] <;> decide

def changeForm {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (F : polyGrading R 3 6) : polyGrading S 3 6 :=
  ⟨MvPolynomial.map f F.val, (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 F.property).map f)⟩

theorem changeForm_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (F : polyGrading R 3 6) :
    changeForm g (changeForm f F) = changeForm (g.comp f) F := by
  apply Subtype.ext
  exact MvPolynomial.map_map _ _ _

def universalForm (k : Type u) [Field k] : polyGrading (CoefficientRing k) 3 6 :=
  ⟨∑ e : Index, MvPolynomial.monomial e.val (MvPolynomial.X e),
    (MvPolynomial.mem_homogeneousSubmodule _ _).2
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ =>
        MvPolynomial.isHomogeneous_monomial _
          (Stacks.UniversalForms.degree_of_mem_exponents 3 6 e.property))⟩

private theorem coeff_monomial_sum {ι τ R : Type*} [Fintype ι] [CommRing R]
    (v : ι → τ →₀ ℕ) (inj : Function.Injective v) (c : ι → R) (e : ι) :
    (∑ j : ι, MvPolynomial.monomial (v j) (c j)).coeff (v e) = c e := by
  classical
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro j _ h
    exact (MvPolynomial.coeff_monomial (v e) (v j) (c j)).trans (if_neg (inj.ne h))
  · simp

set_option maxRecDepth 6000 in
theorem universal_coeff (k : Type u) [Field k] (e : Index) :
    (universalForm k).val.coeff e.val = MvPolynomial.X e :=
  coeff_monomial_sum (fun j : Index => j.val) Subtype.val_injective (MvPolynomial.X (R := k)) e

private theorem changeForm_coeff {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (F : polyGrading R 3 6) (v : Fin 4 →₀ ℕ) :
    (changeForm σ F).val.coeff v = σ (F.val.coeff v) := MvPolynomial.coeff_map σ F.val v

private theorem degree_mem {v : Fin 4 →₀ ℕ} (hv : v.degree = 6) :
    v ∈ Stacks.UniversalForms.Exponents 3 6 := by
  rw [Finset.mem_finsuppAntidiag]
  exact ⟨(Finsupp.degree_eq_sum v).symm.trans hv, Finset.subset_univ _⟩

theorem some_coefficient {K : Type u} [Field K] (F : polyGrading K 3 6) (hn : F.val ≠ 0) :
    ∃ e : Index, F.val.coeff e.val ≠ 0 := by
  obtain ⟨v, hv⟩ := MvPolynomial.support_nonempty.mpr hn
  have nz := MvPolynomial.mem_support_iff.mp hv
  have hd := (MvPolynomial.mem_homogeneousSubmodule 6 F.val).mp F.property nz
  exact ⟨⟨v, degree_mem (by rwa [Finsupp.degree_eq_weight_one])⟩, nz⟩

abbrev evalCoeffs (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (F : polyGrading K 3 6) : CoefficientRing k →+* K :=
  MvPolynomial.eval₂Hom (algebraMap k K) (fun e : Index => F.val.coeff e.val)

set_option maxRecDepth 6000 in
theorem specialize_universal (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (F : polyGrading K 3 6) : changeForm (evalCoeffs k F) (universalForm k) = F := by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro v
  by_cases hv : v.degree = 6
  · let e : Index := ⟨v, degree_mem hv⟩
    exact (changeForm_coeff (evalCoeffs k F) (universalForm k) v).trans
      ((congrArg (evalCoeffs k F) (universal_coeff k e)).trans
        (MvPolynomial.eval₂Hom_X' (algebraMap k K) (fun j : Index => F.val.coeff j.val) e))
  · exact (((MvPolynomial.mem_homogeneousSubmodule 6 _).mp
      (changeForm (evalCoeffs k F) (universalForm k)).property).coeff_eq_zero (d := v) hv).trans
      (((MvPolynomial.mem_homogeneousSubmodule 6 F.val).mp F.property).coeff_eq_zero (d := v) hv).symm

theorem pderiv_fermat (k : Type u) [Field k] (j : Fin 4) :
    MvPolynomial.pderiv j (fermat k).val = 6 * MvPolynomial.X j ^ 5 := by
  classical
  change MvPolynomial.pderiv j (∑ i : Fin 4, MvPolynomial.X i ^ 6) = _
  rw [map_sum]
  simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_apply, Finset.sum_ite_eq']

theorem fermat_nonzero (k : Type u) [Field k] [CharZero k] : (fermat k).val ≠ 0 := by
  intro h
  have d := pderiv_fermat k 0
  rw [h, map_zero] at d
  exact (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := k) (0 : Fin 4)))) d.symm

theorem fermat_smooth (k : Type u) [Field k] [CharZero k] : IsSmoothSexticBranch (fermat k) := by
  let F := fermat k
  refine Stacks.ProjectiveChart.smooth_of_ker_eq_zeroScheme F (sexticIdeal F).subschemeι
    (Scheme.IdealSheafData.ker_subschemeι _) fun i => ⟨5, ?_⟩
  have h6 : (6 : k) ≠ 0 := by norm_num
  have power : MvPolynomial.X i ^ 5 = C (6 : k)⁻¹ * MvPolynomial.pderiv i F.val := by
    rw [show MvPolynomial.pderiv i F.val = 6 * MvPolynomial.X i ^ 5 from pderiv_fermat k i,
      ← mul_assoc, ← (map_ofNat (C : k →+* MvPolynomial (Fin 4) k) 6), ← C_mul,
      inv_mul_cancel₀ h6, C_1, one_mul]
  rw [power]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

end
end FanoThreefolds.PanelE.SexticParameters

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

namespace FanoThreefolds.PanelE.SexticParameters
noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

abbrev P (R : Type u) [CommRing R] := AlgebraicGeometry.Proj (polyGrading R 3)
abbrev line (R : Type u) [CommRing R] (n : ℤ) : (P R).Modules := twistingSheaf (polyGrading R 3) n

local instance familyTwistInvertible (R : Type u) [CommRing R] (d : ℤ) :
    Stacks.Ample.IsInvertibleModule (P R) (line R d) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading R 3) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 3) d

/-- The branch is the zero scheme of the literal degree-six section, for any coefficient ring. -/
def branch (F : polyGrading R 3 6) : (P R).IdealSheafData :=
  zeroScheme (P R) (line R 6) (degreeSection (polyGrading R 3) 6 F)

abbrev project (F : polyGrading R 3 6) : (branch F).subscheme ⟶ Spec (.of R) :=
  (branch F).subschemeι ≫ projToSpecCoeff R 3

theorem ambient_cartesian (f : R →+* S) :
    IsPullback (projModelMap 3 f) (projToSpecCoeff S 3) (projToSpecCoeff R 3)
      (Spec.map (CommRingCat.ofHom f)) := by
  rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
  exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec R S 3 f).flip

theorem branch_comap (f : R →+* S) (F : polyGrading R 3 6) :
    (branch F).comap (projModelMap 3 f) = branch (changeForm f F) := by
  let h := projModelMap 3 f
  let L := line R (6 : ℤ)
  let N := line S (6 : ℤ)
  let a := degreeSection (polyGrading R 3) 6 F
  let b := degreeSection (polyGrading S 3) 6 (changeForm f F)
  let e : (Scheme.Modules.pullback h).obj L ≅ N := projModelTwistTransport 3 f 6
  letI : Stacks.Ample.IsInvertibleModule (P S) ((Scheme.Modules.pullback h).obj L) :=
    isInvertible_pullbackObj h L
  have pin : e.hom.app ⊤ (pullbackGlobalSections h L a) = b :=
    (congrArg (fun w : Γ((Scheme.Modules.pullback h).obj L, ⊤) => e.hom.app ⊤ w)
        (pullbackGlobalSections_eq_pullbackSectionTop h L a)).trans
      (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection 3 f 6 F)
  exact (Stacks.Divisors.zeroScheme_pullback h L a).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections h L a)).symm.trans
      (congrArg (fun w : Γ(N, ⊤) => zeroScheme (P S) N w) pin))

private theorem closed_square {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (J : X.IdealSheafData) (h : I.comap f = J) :
    ∃ g : J.subscheme ⟶ I.subscheme, IsPullback g J.subschemeι I.subschemeι f := by
  subst J
  let g := Scheme.IdealSheafData.subschemeMap _ _ f (I.le_map_comap f)
  have q : IsPullback (I.comap f).subschemeι g f I.subschemeι :=
    IsPullback.of_iso_pullback ⟨by simp [g]⟩ (I.comapIso f)
      (I.comapIso_hom_fst f) (I.comapIso_hom_snd f)
  exact ⟨g, q.flip⟩

/-- Fibre comparison with both the ambient triangle and the actual hyperplane line bundle. -/
theorem branch_cartesian (f : R →+* S) (F : polyGrading R 3 6) :
    ∃ g : (branch (changeForm f F)).subscheme ⟶ (branch F).subscheme,
      IsPullback g (project (changeForm f F)) (project F) (Spec.map (CommRingCat.ofHom f)) ∧
      g ≫ (branch F).subschemeι = (branch (changeForm f F)).subschemeι ≫ projModelMap 3 f ∧
      Nonempty ((Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pullback (branch F).subschemeι).obj (line R 1)) ≅
        (Scheme.Modules.pullback (branch (changeForm f F)).subschemeι).obj (line S 1)) := by
  obtain ⟨g, sq⟩ := closed_square (branch F) (projModelMap 3 f) _ (branch_comap f F)
  refine ⟨g, sq.paste_vert (ambient_cartesian f), sq.w, ?_⟩
  let j := (branch (changeForm f F)).subschemeι
  let O := line R 1
  exact ⟨(Scheme.Modules.pullbackComp g (branch F).subschemeι).app O ≪≫
    (Scheme.Modules.pullbackCongr sq.w).app O ≪≫
    ((Scheme.Modules.pullbackComp j (projModelMap 3 f)).app O).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (projModelTwistTransport 3 f 1)⟩

/-- The original field branch of the sextic is the polarized fibre of the universal polynomial. -/
theorem prescribed_branch_fibre (k : Type u) [Field k] {K : Type u} [Field K]
    [Algebra k K] (F : polyGrading K 3 6) :
    ∃ g : (sexticIdeal F).subscheme ⟶ (branch (universalForm k)).subscheme,
      IsPullback g ((sexticIdeal F).subschemeι ≫ projToSpecCoeff K 3) (project (universalForm k))
        (parameterMap k F) ∧
      g ≫ (branch (universalForm k)).subschemeι = (sexticIdeal F).subschemeι ≫
        projModelMap 3 (evalCoeffs k F) ∧
      Nonempty ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback
        (branch (universalForm k)).subschemeι).obj (line (CoefficientRing k) 1)) ≅
        (Scheme.Modules.pullback (sexticIdeal F).subschemeι).obj (doubleSolidTwist K 1)) := by
  have h := branch_cartesian (evalCoeffs k F) (universalForm k)
  rw [specialize_universal] at h
  exact h

private theorem cartier_transport {X Y Z : Scheme.{u}} (I : Z.IdealSheafData)
    (e : X ≅ Y) (f : Y ⟶ Z) (g : X ⟶ Z) (tri : e.hom ≫ f = g)
    (J : Y.IdealSheafData) (hj : I.comap f = J) (hc : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g) := by
  rw [← tri, I.comap_comp e.hom f, hj]
  exact Stacks.Divisors.isPullbackDefined_of_flat e.hom J hc

/-- A unit polynomial coefficient ensures every residue-field fibre is an effective Cartier
divisor, and hence that the equation is relatively Cartier over the whole chart. -/
theorem relativeCartier_of_unit_coeff (F : polyGrading R 3 6)
    (e : Index) (he : IsUnit (F.val.coeff e.val)) :
    Stacks.Divisors.IsRelativeEffectiveCartierDivisor (projToSpecCoeff R 3) (branch F) := by
  let p := projToSpecCoeff R 3
  letI : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R 3
  refine Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres
    p (branch F) (AlgebraicGeometry.isLocallyPrincipal_zeroScheme _ _ _) ?_
  intro a
  let K : Type u := (Spec (.of R)).residueField a
  let q := (Spec (.of R)).fromSpecResidueField a
  let σ : R →+* K := (Spec.preimage q).hom
  have hq : Spec.map (CommRingCat.ofHom σ) = q := Spec.map_preimage q
  have sq : IsPullback (projModelMap 3 σ) (projToSpecCoeff K 3) p q := by
    rw [← hq]
    exact ambient_cartesian σ
  have nonzero : (changeForm σ F).val ≠ 0 := by
    intro z
    have hz := congrArg (fun G : MvPolynomial (Fin 4) K => G.coeff e.val) z
    change (MvPolynomial.map σ F.val).coeff e.val = 0 at hz
    rw [MvPolynomial.coeff_map] at hz
    exact (he.map σ).ne_zero hz
  have hc : Stacks.Divisors.IsEffectiveCartierDivisor (branch (changeForm σ F)) :=
    sexticCartier (changeForm σ F) nonzero
  exact cartier_transport (branch F) sq.isoPullback.symm (projModelMap 3 σ) (p.fiberι a)
    sq.isoPullback_inv_fst (branch (changeForm σ F)) (branch_comap σ F) hc

end
end FanoThreefolds.PanelE.SexticParameters

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.SexticParameters
noncomputable section

/-- Remove the proper image of the points at which the projective family is nonsmooth. -/
def fullSmoothOpen {X B : Scheme.{u}} (f : X ⟶ B) [IsProper f] [LocallyOfFinitePresentation f] :
    B.Opens :=
  ⟨(f '' ((f.smoothLocus : Set X)ᶜ))ᶜ,
    (f.isClosedMap _ f.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩

theorem smoothOpen_field_fibre {X B : Scheme.{u}} (f : X ⟶ B) [IsProper f]
    [LocallyOfFinitePresentation f] [Flat f] {K : Type u} [Field K]
    (q : Spec (.of K) ⟶ B) {T : Scheme.{u}} (g : T ⟶ X) (t : T ⟶ Spec (.of K))
    [LocallyOfFinitePresentation t] (sq : IsPullback g t f q) :
    q (IsLocalRing.closedPoint K) ∈ fullSmoothOpen f ↔ Smooth t := by
  let a := q (IsLocalRing.closedPoint K)
  have hmem : a ∈ fullSmoothOpen f ↔ ∀ x : X, f x = a → x ∈ f.smoothLocus := by
    change a ∉ f '' ((f.smoothLocus : Set X)ᶜ) ↔ _
    constructor
    · intro h x hx
      by_contra hn
      exact h ⟨x, hn, hx⟩
    · intro h ⟨x,hn,hx⟩
      exact hn (h x hx)
  change a ∈ fullSmoothOpen f ↔ Smooth t
  rw [hmem, ← Scheme.Hom.smoothLocus_eq_top_iff]
  have loc := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (Or.inl (inferInstance : Flat f))
  constructor
  · intro h
    rw [loc]
    apply top_le_iff.mp
    intro z _
    apply h
    have pt := congrArg (fun m : T ⟶ B => m z) sq.w
    simpa only [a, Scheme.Hom.comp_apply, Subsingleton.elim (t z) (IsLocalRing.closedPoint K)] using pt
  · intro h x hx
    obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint K) hx
    rw [← hz]
    change z ∈ g ⁻¹ᵁ f.smoothLocus
    simp [← loc, h]

private theorem project_proper {R : Type u} [CommRing R] (F : polyGrading R 3 6) :
    IsProper (project F) := by
  letI : IsProper (projToSpecCoeff R 3) :=
    Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R 3
  dsimp only [project]
  infer_instance

private theorem project_presentation {R : Type u} [CommRing R] [IsNoetherianRing R]
    (F : polyGrading R 3 6) : LocallyOfFinitePresentation (project F) := by
  letI : Smooth (projToSpecCoeff R 3) := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R 3
  letI : IsLocallyNoetherian (P R) := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff R 3)
  dsimp only [project]
  infer_instance

attribute [local instance] project_proper project_presentation

variable (k : Type u) [Field k]

/-- The principal affine open on which a specified monomial coefficient is invertible. -/
abbrev ChartRing (e : Index) := Localization.Away (MvPolynomial.X e : CoefficientRing k)

abbrev chartScalar (e : Index) : CoefficientRing k →+* ChartRing k e :=
  algebraMap _ _

abbrev chartInclusion (e : Index) : Spec (.of (ChartRing k e)) ⟶ ParameterSpace k :=
  Spec.map (CommRingCat.ofHom (chartScalar k e))

def chartForm (e : Index) : polyGrading (ChartRing k e) 3 6 :=
  changeForm (chartScalar k e) (universalForm k)

theorem unit_chart_coeff (e : Index) :
    IsUnit ((chartForm k e).val.coeff e.val) := by
  change IsUnit ((MvPolynomial.map (chartScalar k e) (universalForm k).val).coeff e.val)
  rw [MvPolynomial.coeff_map, universal_coeff]
  exact IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X e)

theorem chart_flat (e : Index) : Flat (project (chartForm k e)) :=
  (relativeCartier_of_unit_coeff (chartForm k e) e (unit_chart_coeff k e)).2

def chartGood (e : Index) : (Spec (.of (ChartRing k e))).Opens :=
  fullSmoothOpen (project (chartForm k e))

/-- The union over all coefficient pivots excludes the zero equation. -/
def goodOpen : (ParameterSpace k).Opens :=
  ⨆ e : Index, chartInclusion k e ''ᵁ chartGood k e

variable {K : Type u} [Field K] [Algebra k K]

theorem chart_form_specializes (e : Index) (F : polyGrading K 3 6)
    (σ : ChartRing k e →+* K) (h : σ.comp (chartScalar k e) = evalCoeffs k F) :
    changeForm σ (chartForm k e) = F := by
  rw [chartForm, changeForm_comp, h, specialize_universal]

theorem chart_equation_nonzero (e : Index) (F : polyGrading K 3 6)
    (σ : ChartRing k e →+* K) (h : σ.comp (chartScalar k e) = evalCoeffs k F) :
    F.val ≠ 0 := by
  have unit := (unit_chart_coeff k e).map σ
  have formula : F.val.coeff e.val = σ ((chartForm k e).val.coeff e.val) := by
    have w := congrArg (fun G : polyGrading K 3 6 => G.val.coeff e.val)
      (chart_form_specializes k e F σ h)
    exact w.symm.trans (MvPolynomial.coeff_map σ (chartForm k e).val e.val)
  intro hz
  rw [hz] at formula
  change 0 = σ ((chartForm k e).val.coeff e.val) at formula
  exact unit.ne_zero formula.symm

theorem chart_mem_iff (e : Index) (F : polyGrading K 3 6)
    (σ : ChartRing k e →+* K) (h : σ.comp (chartScalar k e) = evalCoeffs k F) :
    (Spec.map (CommRingCat.ofHom σ)) (IsLocalRing.closedPoint K) ∈ chartGood k e ↔
      IsSmoothSexticBranch F := by
  letI := chart_flat k e
  have z := branch_cartesian σ (chartForm k e)
  rw [chart_form_specializes k e F σ h] at z
  obtain ⟨g, sq, _, _⟩ := z
  exact smoothOpen_field_fibre (project (chartForm k e)) _ g (project F) sq

private theorem chart_triangle (e : Index) (F : polyGrading K 3 6)
    (σ : ChartRing k e →+* K) :
    (Spec.map (CommRingCat.ofHom σ) ≫ chartInclusion k e = parameterMap k F) ↔
      σ.comp (chartScalar k e) = evalCoeffs k F := by
  change (Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom (chartScalar k e)) =
    Spec.map (CommRingCat.ofHom (evalCoeffs k F))) ↔ _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  constructor
  · intro he
    exact congrArg (fun f : CommRingCat.of (CoefficientRing k) ⟶ CommRingCat.of K => f.hom)
      (Spec.map_injective he)
  · intro he
    rw [he]

theorem mem_goodOpen_iff (F : polyGrading K 3 6) :
    parameterMap k F (IsLocalRing.closedPoint K) ∈ goodOpen k ↔
      F.val ≠ 0 ∧ IsSmoothSexticBranch F := by
  let a := IsLocalRing.closedPoint K
  let q := parameterMap k F
  change q a ∈ (⨆ e : Index, chartInclusion k e ''ᵁ chartGood k e) ↔ _
  rw [TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨e, y, hy, wy⟩
    let j := chartInclusion k e
    have cover : Set.range q ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z a]
      exact ⟨y, wy⟩
    let t := IsOpenImmersion.lift j q cover
    let σ : ChartRing k e →+* K := (Spec.preimage t).hom
    have tri : Spec.map (CommRingCat.ofHom σ) ≫ j = q := by
      have eq : Spec.map (CommRingCat.ofHom σ) = t := Spec.map_preimage t
      rw [eq]
      exact IsOpenImmersion.lift_fac j q cover
    have he := (chart_triangle k e F σ).mp tri
    have wy' : j ((Spec.map (CommRingCat.ofHom σ)) a) = q a :=
      congrArg (fun f : Spec (.of K) ⟶ ParameterSpace k => f a) tri
    have eqy := j.isOpenEmbedding.injective (wy'.trans wy.symm)
    refine ⟨chart_equation_nonzero k e F σ he, (chart_mem_iff k e F σ he).mp ?_⟩
    rwa [eqy]
  · rintro ⟨hn, hs⟩
    obtain ⟨e, he⟩ := some_coefficient F hn
    have hu : IsUnit (evalCoeffs k F (MvPolynomial.X e)) := by
      change IsUnit ((MvPolynomial.eval₂Hom _ _) (MvPolynomial.X e))
      rw [MvPolynomial.eval₂Hom_X']
      exact he.isUnit
    let σ : ChartRing k e →+* K :=
      IsLocalization.Away.lift (S := ChartRing k e) (MvPolynomial.X e) hu
    have fac : σ.comp (chartScalar k e) = evalCoeffs k F :=
      IsLocalization.Away.lift_comp (S := ChartRing k e) (MvPolynomial.X e) hu
    refine ⟨e, (Spec.map (CommRingCat.ofHom σ)) a, (chart_mem_iff k e F σ fac).mpr hs, ?_⟩
    exact congrArg (fun f : Spec (.of K) ⟶ ParameterSpace k => f a)
      ((chart_triangle k e F σ).mpr fac)

end
end FanoThreefolds.PanelE.SexticParameters

end

section

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE

/-- The Fermat point and the full open, independently of the Picard and canonical
invariants of the double cover. -/
theorem genusTwo_sexticParameterOpen (k : Type u) [Field k] [CharZero k] :
    let U := SexticParameters.goodOpen k
    SexticParameters.parameterMap k (SexticParameters.fermat k) (IsLocalRing.closedPoint k) ∈ U ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (F : polyGrading K 3 6),
        SexticParameters.parameterMap k F (IsLocalRing.closedPoint K) ∈ U ↔
          F.val ≠ 0 ∧ IsSmoothSexticBranch F := by
  exact ⟨(SexticParameters.mem_goodOpen_iff k _).mpr
    ⟨SexticParameters.fermat_nonzero k, SexticParameters.fermat_smooth k⟩,
    fun K _ _ F => SexticParameters.mem_goodOpen_iff k F⟩

/-- At every geometric coefficient point of the open the actual cyclic model has the supplied
invariants, and its branch and its direct-image algebra agree with its input equation. -/
theorem genusTwo_parameter_cover_of_construction (models : GenusTwoConstructionStatement.{u})
    (k : Type u) [Field k] [CharZero k] {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (F : polyGrading K 3 6) (mem : SexticParameters.parameterMap k F (IsLocalRing.closedPoint K) ∈
      SexticParameters.goodOpen k) :
    SexticBranchIdealAgreement F ∧ HasSexticPushforwardAlgebra (sexticDoubleProjection F) F ∧
      SexticDoubleSolidConclusion (sexticDoubleProjection F) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hn, hs⟩ := (SexticParameters.mem_goodOpen_iff k F).mp mem
  exact (models K F hn hs).2.2.2

theorem genusTwoExistence_of_construction (models : GenusTwoConstructionStatement.{u}) :
    GenusTwoExistenceStatement.{u} := by
  refine ⟨SexticParameters.card_index, ?_⟩
  intro k _ _ _
  obtain ⟨fermat, test⟩ := genusTwo_sexticParameterOpen k
  refine ⟨SexticParameters.goodOpen k, fermat, ?_⟩
  intro K _ _ F
  refine ⟨test K F, ?_⟩
  intro _ mem
  exact (genusTwo_parameter_cover_of_construction models k F mem).2.2

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE

/-- The nonempty smooth open parametrizes actual rank-one index-one sextic double solids. -/
theorem genusTwoExistenceStatement_proved : GenusTwoExistenceStatement.{u} :=
  genusTwoExistence_of_construction genusTwoConstructionStatement_proved

/-- The explicit Fermat sextic over the original field supplies a polarized example. -/
theorem genusTwoFermatDoubleSolid (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    let F := SexticParameters.fermat k
    F.val ≠ 0 ∧ IsSmoothSexticBranch F ∧ SexticDoubleSolidConclusion (sexticDoubleProjection F) := by
  intro F
  obtain ⟨U, mem, test⟩ := genusTwoExistenceStatement_proved.{u}.2 k
  have fibre := test k F
  exact ⟨(fibre.1.mp mem).1, (fibre.1.mp mem).2, fibre.2 mem⟩

end FanoThreefolds.PanelE

end
