import FanoThreefolds.PanelEGenusFourTarget
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
import FanoThreefolds.QuadricsDiagonalSmooth
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import FanoThreefolds.PanelEGenusFourModel
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre
import StacksFrontier.AlgebraicGeometry.LocallyPrincipalPullback.Basic
import FanoThreefolds.PanelEGenusTwoSexticExistence
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness

section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport projToSpecCoeff_eq_projModelToSpec)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusFour.Family
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem coefficient_counts : Fintype.card (Exponents 2) = 21 ∧ Fintype.card (Exponents 3) = 56 := by
  classical
  constructor <;> simp only [Exponents, Stacks.UniversalForms.Exponents, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin] <;> decide

private theorem reconstruct {K : Type u} [Field K] {d : ℕ} (g : polyGrading K 5 d) :
    ∑ a : Exponents d, MvPolynomial.monomial a.val (g.val.coeff a.val) = g.val := by
  classical
  rw [Finset.sum_coe_sort (Stacks.UniversalForms.Exponents 5 d)
    (fun a => MvPolynomial.monomial a (g.val.coeff a))]
  conv_rhs => rw [g.val.as_sum]
  symm
  refine Finset.sum_subset (fun e he => ?_) (fun e _ he => ?_)
  · rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_,Finset.subset_univ _⟩
    rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
    exact g.2 (MvPolynomial.mem_support_iff.mp he)
  · rw [MvPolynomial.notMem_support_iff.mp he,MvPolynomial.monomial_zero]

theorem specialize_forms (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q : polyGrading K 5 2) (c : polyGrading K 5 3) :
    MvPolynomial.map (specialize k q c) (universalForm k 2 Sum.inl).val = q.val ∧
    MvPolynomial.map (specialize k q c) (universalForm k 3 Sum.inr).val = c.val := by
  classical
  constructor
  · simpa only [universalForm,map_sum,MvPolynomial.map_monomial,specialize,MvPolynomial.eval₂Hom_X',Sum.elim_inl] using reconstruct q
  · simpa only [universalForm,map_sum,MvPolynomial.map_monomial,specialize,MvPolynomial.eval₂Hom_X',Sum.elim_inr] using reconstruct c

private theorem ringLine (R : Type u) [CommRing R] (d : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading R 5)) (twistingSheaf (polyGrading R 5) d) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 5) d
attribute [local instance] ringLine

/-- Scheme-theoretic vanishing of a homogeneous equation commutes with any coefficient change. -/
theorem comap_ringEquationIdeal {R T : Type u} [CommRing R] [CommRing T] (h : R →+* T) {d : ℕ}
    (a : polyGrading R 5 d) (b : polyGrading T 5 d) (eqn : MvPolynomial.map h a.val = b.val) :
    (ringEquationIdeal a).comap (projModelMap 5 h) = ringEquationIdeal b := by
  let f := projModelMap 5 h
  let L : (AlgebraicGeometry.Proj (polyGrading R 5)).Modules := twistingSheaf (polyGrading R 5) (d : ℤ)
  let T' : (AlgebraicGeometry.Proj (polyGrading T 5)).Modules := twistingSheaf (polyGrading T 5) (d : ℤ)
  let e : (Scheme.Modules.pullback f).obj L ≅ T' := projModelTwistTransport 5 h d
  let z := degreeSection (polyGrading R 5) d a
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading T 5)) ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) = degreeSection (polyGrading T 5) d b := by
    refine (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L,⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans ?_
    exact (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection 5 h d a).trans
      (congrArg (degreeSection (polyGrading T 5) d) (Subtype.ext eqn))
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(T', ⊤) => zeroScheme (AlgebraicGeometry.Proj (polyGrading T 5)) T' w) transport))

theorem fiberComparison_proved (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q : polyGrading K 5 2) (c : polyGrading K 5 3) : FiberComparison k q c := by
  let h := specialize k q c
  let m := ambientMap k q c
  let I := universalIdeal k
  let J := pairIdeal q c
  have ambient : IsPullback m (projToSpecCoeff K 5) (projToSpecCoeff (Coeff k) 5) (point k q c) := by
    change IsPullback (projModelMap 5 h) (projToSpecCoeff K 5) (projToSpecCoeff (Coeff k) 5) _
    rw [projToSpecCoeff_eq_projModelToSpec,projToSpecCoeff_eq_projModelToSpec]
    exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec (Coeff k) K 5 h).flip
  have mapped := specialize_forms k q c
  have eqn : I.comap m = J := by
    change (ringEquationIdeal (universalForm k 2 Sum.inl) ⊔ ringEquationIdeal (universalForm k 3 Sum.inr)).comap
      (projModelMap 5 h) = ringEquationIdeal q ⊔ ringEquationIdeal c
    rw [Scheme.IdealSheafData.comap_sup,comap_ringEquationIdeal h _ q mapped.1,comap_ringEquationIdeal h _ c mapped.2]
  have existsSquare (Z : (AlgebraicGeometry.Proj (polyGrading K 5)).IdealSheafData) (same : I.comap m = Z) :
      ∃ f : Z.subscheme ⟶ I.subscheme, IsPullback f Z.subschemeι I.subschemeι m := by
    subst Z
    let f := Scheme.IdealSheafData.subschemeMap _ _ m (I.le_map_comap m)
    have square : IsPullback (I.comap m).subschemeι f m I.subschemeι :=
      IsPullback.of_iso_pullback ⟨by simp [f]⟩ (I.comapIso m) (I.comapIso_hom_fst m) (I.comapIso_hom_snd m)
    exact ⟨f,square.flip⟩
  obtain ⟨f,square⟩ := existsSquare J eqn
  refine ⟨?_,f,square.paste_vert ambient,square.w,?_⟩
  · change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : k →+* K => Spec.map (CommRingCat.ofHom f))
    apply RingHom.ext
    intro x
    exact MvPolynomial.eval₂Hom_C _ _ _
  · let L := twistingSheaf (polyGrading (Coeff k) 5) (1 : ℤ)
    exact ⟨(Scheme.Modules.pullbackComp f I.subschemeι).app L ≪≫
      (Scheme.Modules.pullbackCongr square.w).app L ≪≫
      ((Scheme.Modules.pullbackComp J.subschemeι m).app L).symm ≪≫
      (Scheme.Modules.pullback J.subschemeι).mapIso (projModelTwistTransport 5 h 1)⟩

end
end FanoThreefolds.PanelE.GenusFour.Family

end

section

open scoped BigOperators

namespace FanoThreefolds.PanelE.GenusFour

private theorem squareSum_ne_zero_of_constant_support {K ι : Type*}
    [CommRing K] [IsDomain K] [CharZero K] [Fintype ι]
    (x : ι → K) (r : ι) (hr : x r ≠ 0)
    (constant : ∀ i, x i ≠ 0 → x i = x r) : ∑ i, x i ^ 2 ≠ 0 := by
  classical
  let c (i : ι) : ℕ := if x i = 0 then 0 else 1
  have pos : 0 < ∑ i, c i :=
    lt_of_lt_of_le (show 0 < c r by simp [c, hr])
      (Finset.single_le_sum (f := c) (fun i _ => Nat.zero_le _) (Finset.mem_univ r))
  have eqn : ((∑ i, c i : ℕ) : K) * (x r)^2 = ∑ i, x i ^ 2 := by
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i = 0
    · simp [c, hi]
    · simp [c, hi, constant i hi, hr]
  rw [← eqn]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') (pow_ne_zero _ hr)

/-- A nonzero vector on the diagonal quadric has two independent gradient
columns for the quadric and the cubic omitting the zeroth coordinate. -/
theorem example_homogeneous_minor {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (x : Fin 6 → K) (r : Fin 6) (hr : x r ≠ 0) (hq : ∑ i, x i ^ 2 = 0) :
    ∃ p q : Fin 6, x p * (if q = 0 then 0 else x q ^ 2) -
      (if p = 0 then 0 else x p ^ 2) * x q ≠ 0 := by
  classical
  by_cases hz : x 0 = 0
  · have rn : r ≠ 0 := fun h => hr (by simpa only [h] using hz)
    by_contra! vanish
    refine squareSum_ne_zero_of_constant_support x r hr (fun i hi => ?_) hq
    have inz : i ≠ 0 := fun h => hi (by simpa only [h] using hz)
    have det := vanish r i
    simp only [if_neg rn, if_neg inz] at det
    have prod : (x r * x i) * (x i - x r) = 0 := by linear_combination det
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero hr hi))
  · obtain ⟨q, hq0, hqx⟩ : ∃ q : Fin 6, q ≠ 0 ∧ x q ≠ 0 := by
      by_contra! vanish
      rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [vanish i hi]) (by simp)] at hq
      exact pow_ne_zero 2 hz hq
    exact ⟨0, q, by simpa [hq0] using mul_ne_zero hz (pow_ne_zero 2 hqx)⟩

/-- Euler's two homogeneous identities allow both columns to be taken away
from the projective coordinate inverted on the chosen affine chart. -/
theorem affine_minor_of_euler {K ι : Type*} [CommRing K] [IsDomain K] [Fintype ι]
    (x f g : ι → K) (j : ι) (hj : x j ≠ 0)
    (hf : ∑ i, x i * f i = 0) (hg : ∑ i, x i * g i = 0)
    (full : ∃ p q, f p * g q - g p * f q ≠ 0) :
    ∃ p q, p ≠ j ∧ q ≠ j ∧ p ≠ q ∧ f p * g q - g p * f q ≠ 0 := by
  classical
  by_contra! vanish
  have away (p q : ι) (hp : p ≠ j) (hq : q ≠ j) : f p * g q - g p * f q = 0 := by
    by_cases e : p = q
    · subst p; ring
    · exact vanish p q hp hq e
  have fromj (q : ι) (hq : q ≠ j) : f j * g q - g j * f q = 0 := by
    have w : ∑ p, x p * (f p * g q - g p * f q) = 0 := calc
      _ = (∑ p, x p * f p) * g q - (∑ p, x p * g p) * f q := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = 0 := by rw [hf, hg]; ring
    rw [Finset.sum_eq_single j (fun p _ hp => by rw [away p q hp hq, mul_zero]) (by simp)] at w
    exact (mul_eq_zero.mp w).resolve_left hj
  obtain ⟨p, q, bad⟩ := full
  apply bad
  by_cases hp : p = j
  · subst p
    by_cases hq : q = j
    · subst q; ring
    · exact fromj q hq
  · by_cases hq : q = j
    · subst q
      linear_combination -(fromj p hp)
    · exact away p q hp hq

/-- At every point of each affine chart on the example, a two-equation
Jacobian minor is nonzero, including over all characteristic-zero domains. -/
theorem example_affine_minor {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (x : Fin 6 → K) (j : Fin 6) (hj : x j ≠ 0)
    (hq : ∑ i, x i ^ 2 = 0) (hc : ∑ i, (if i = 0 then 0 else x i ^ 3) = 0) :
    ∃ p q : Fin 6, p ≠ j ∧ q ≠ j ∧ p ≠ q ∧
      (2 * x p) * (if q = 0 then 0 else 3 * x q ^ 2) -
      (if p = 0 then 0 else 3 * x p ^ 2) * (2 * x q) ≠ 0 := by
  classical
  let g (i : Fin 6) := if i = 0 then 0 else x i ^ 2
  have hx : ∑ i, x i * x i = 0 := by simpa [pow_two] using hq
  have hg : ∑ i, x i * g i = 0 := calc
    _ = ∑ i, (if i = 0 then 0 else x i ^ 3) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : i = 0 <;> simp [g, e] <;> ring
    _ = 0 := hc
  obtain ⟨p, q, hp, hqj, hpq, det⟩ :=
    affine_minor_of_euler x x g j hj hx hg (example_homogeneous_minor x j hj hq)
  refine ⟨p, q, hp, hqj, hpq, ?_⟩
  have scalar : (6 : K) ≠ 0 := by norm_num
  apply ne_of_eq_of_ne _ (mul_ne_zero scalar det)
  by_cases ep : p = 0 <;> by_cases eq : q = 0 <;> simp [g, ep, eq] <;> ring

end FanoThreefolds.PanelE.GenusFour

end

section

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped BigOperators Pointwise

namespace FanoThreefolds.PanelE.GenusFour

universe u

noncomputable def exampleQuadric (k : Type u) [Field k] : polyGrading k 5 2 :=
  diagonalQuadric (fun _ => (1 : k))

noncomputable def exampleCubic (k : Type u) [Field k] : polyGrading k 5 3 :=
  ⟨∑ i : Fin 6, if i = 0 then 0 else X i ^ 3,
    MvPolynomial.IsHomogeneous.sum Finset.univ
      (fun i : Fin 6 => if i = 0 then (0 : MvPolynomial (Fin 6) k) else X i ^ 3) 3 fun i _ => by
      split
      · exact MvPolynomial.isHomogeneous_zero (σ := Fin 6) (R := k) 3
      · exact MvPolynomial.isHomogeneous_X_pow (R := k) i 3⟩

/-- The two potentially different positive degrees ensure properness of their ideal.
Regularity in the quotient by the first equation is relative primeness in the UFD. -/
theorem regularPair_of_relPrime {k : Type u} [Field k]
    (Q : polyGrading k 5 2) (F : polyGrading k 5 3) (hQ : Q.val ≠ 0)
    (cop : IsRelPrime Q.val F.val) : RegularPair Q F := by
  let R := MvPolynomial (Fin 6) k
  let ev : R →+* k := MvPolynomial.constantCoeff
  have mem {d : ℕ} (T : polyGrading k 5 d) (hd : d ≠ 0) : T.val ∈ RingHom.ker ev := by
    change T.val.coeff 0 = 0
    exact T.property.coeff_eq_zero (by simpa using Ne.symm hd)
  have proper : Ideal.ofList [Q.val,F.val] ≤ RingHom.ker ev := by
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, sup_le_iff,
      Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    exact ⟨mem Q (by decide), mem F (by decide)⟩
  have second : IsSMulRegular (QuotSMulTop Q.val R) F.val := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    have span : Q.val • (⊤ : Ideal R) = Ideal.span {Q.val} := by
      simp [← Submodule.ideal_span_singleton_smul]
    intro a ha
    rw [span, Ideal.mem_span_singleton] at ha ⊢
    exact cop.dvd_of_dvd_mul_left ha
  change RingTheory.Sequence.IsRegular R [Q.val,F.val]
  constructor
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨fun _ _ h => mul_left_cancel₀ hQ h, second⟩
  · rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact fun e => (RingHom.ker_ne_top ev) (top_unique (e.le.trans proper))

/-- With the zeroth variable distinguished the quadric is monic of degree
two, whereas the cubic is a nonzero coefficient polynomial. -/
theorem example_regular (k : Type u) [Field k] : RegularPair (exampleQuadric k) (exampleCubic k) := by
  classical
  let e := MvPolynomial.finSuccEquiv k 5
  let b : MvPolynomial (Fin 5) k := ∑ i, X i ^ 2
  let d : MvPolynomial (Fin 5) k := ∑ i, X i ^ 3
  have eqQ : e (exampleQuadric k).val = Polynomial.X ^ 2 + Polynomial.C b := by
    change e (∑ i : Fin 6, C (1 : k) * X i ^ 2) = _
    rw [Fin.sum_univ_succ]
    simp [b, e, map_sum, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  have eqF : e (exampleCubic k).val = Polynomial.C d := by
    change e (∑ i : Fin 6, if i = 0 then 0 else X i ^ 3) = _
    rw [Fin.sum_univ_succ]
    simp [d, e, map_sum, MvPolynomial.finSuccEquiv_X_succ]
  have d0 : d ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (Pi.single (0 : Fin 5) (1 : k))) h
    norm_num [d, Fin.sum_univ_succ, Pi.single_apply] at he
  have mon : (e (exampleQuadric k).val).Monic :=
    eqQ.symm ▸ Polynomial.monic_X_pow_add_C b (by decide : 2 ≠ 0)
  apply regularPair_of_relPrime
  · intro h
    exact mon.ne_zero ((congrArg e h).trans (map_zero e))
  · intro q hq hq'
    have deg : (e q).natDegree ≤ 0 := by
      have dvd := map_dvd e hq'
      rw [eqF] at dvd
      simpa using Polynomial.natDegree_le_of_dvd dvd (Polynomial.C_ne_zero.mpr d0)
    have eq := Polynomial.eq_C_of_natDegree_le_zero deg
    have hu := mon.isUnit_leadingCoeff_of_dvd (map_dvd e hq)
    rw [eq, Polynomial.leadingCoeff_C] at hu
    have unit : IsUnit (e q) := by
      rw [eq]
      exact hu.map Polynomial.C
    simpa using unit.map e.symm.toRingHom

end FanoThreefolds.PanelE.GenusFour

end

section

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.GenusFour.Family

/-- The chart coordinate ring of the simultaneous zero scheme uses the two
dehomogenizations of the supplied equations, also at a singular point. -/
theorem pair_chartKernel {k : Type u} [CommRing k] {d₁ d₂ : ℕ} (F : polyGrading k 5 d₁) (G : polyGrading k 5 d₂) (j : Fin 6) :
    let D := ringEquationIdeal F ⊔ ringEquationIdeal G
    RingHom.ker (chartPresentation D.subschemeι j) =
      Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G]) := by
  intro D
  let U : (AlgebraicGeometry.Proj (polyGrading k 5)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 5) (X j), isAffineOpen_basicOpen_X (R := k) j⟩
  let e := sectionsChartEquiv k j
  let J := Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G])
  have eqn {d : ℕ} (T : polyGrading k 5 d) : (ringEquationIdeal T).ideal U = Ideal.span {e (dehomCoeff k j T)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (ringEquationIdeal T), Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k T _ (Scheme.IdealSheafData.ker_subschemeι _) j
  have pair : Set.range ![dehomCoeff k j F, dehomCoeff k j G] =
      {dehomCoeff k j F, dehomCoeff k j G} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp
    · rintro (rfl | hx)
      · exact ⟨0,rfl⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp hx).symm⟩
  have ker : RingHom.ker (D.subschemeι.app U.1).hom = J.map e.toRingHom := by
    dsimp only [J]
    rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Ideal.map_span, pair,
      Set.image_insert_eq, Set.image_singleton, Ideal.span_insert]
    exact congrArg₂ (· ⊔ ·) (eqn F) (eqn G)
  change (RingHom.ker (D.subschemeι.app U.1).hom).comap e.toRingHom = J
  rw [ker]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)

/-- Smoothness of these six explicit chart quotients gives smoothness of the
original scheme with its projection to the coefficient field. -/
theorem pair_smooth_of_chart_quotients {k : Type u} [CommRing k] {d₁ d₂ : ℕ} (F : polyGrading k 5 d₁) (G : polyGrading k 5 d₂)
    (smooth : ∀ j : Fin 6, Algebra.Smooth k
      (MvPolynomial (Fin 5) k ⧸ Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G]))) :
    let D := ringEquationIdeal F ⊔ ringEquationIdeal G
    Smooth (D.subschemeι ≫ projToSpecCoeff k 5) := by
  intro D
  let i := D.subschemeι
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (Q := RingHom.Smooth)
    (fun j : Fin 6 => ⟨subschemeChart i j, isAffineOpen_subschemeChart i j⟩)
    (iSup_subschemeChart_eq_top i) fun j => ?_
  let ψ := ((i ≫ projToSpecCoeff k 5).appLE ⊤ (subschemeChart i j) le_top).hom
  let e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have comp : ψ.comp e.toRingHom = (chartPresentation i j).comp C := by
    ext r
    exact (chartPresentation_C i j r).symm
  let J := Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G])
  have h : RingHom.Smooth ((chartPresentation i j).comp C) := by
    letI : Algebra k Γ(D.subscheme, subschemeChart i j) := ((chartPresentation i j).comp C).toAlgebra
    let eq : (MvPolynomial (Fin 5) k ⧸ J) ≃ₐ[k] Γ(D.subscheme, subschemeChart i j) :=
      { (Ideal.quotEquivOfEq (pair_chartKernel F G j).symm).trans
        (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective i j)) with
        commutes' := fun _ => rfl }
    letI := smooth j
    exact Algebra.Smooth.of_equiv eq
  have finish := RingHom.Smooth.respectsIso.2 (ψ.comp e.toRingHom) e.symm (comp ▸ h)
  rwa [RingHom.comp_assoc, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
    RingHom.ext e.apply_symm_apply, RingHom.comp_id] at finish

end FanoThreefolds.PanelE.GenusFour.Family

end

end

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open scoped BigOperators

universe u
namespace FanoThreefolds.PanelE.GenusFour
attribute [local instance] MvPolynomial.gradedAlgebra

theorem exampleQuadric_val (k : Type u) [Field k] :
    (exampleQuadric k).val = ∑ i : Fin 6, X i ^ 2 := by
  change (∑ i : Fin 6, C (1 : k) * X i ^ 2) = _
  simp

theorem exampleCubic_val (k : Type u) [Field k] :
    (exampleCubic k).val = ∑ i : Fin 5, X i.succ ^ 3 := by
  change (∑ i : Fin 6, if i = 0 then 0 else X i ^ 3) = _
  rw [Fin.sum_univ_succ]
  simp

private theorem quadricDerivative (k : Type u) [Field k] (i : Fin 6) :
    pderiv i (exampleQuadric k).val = 2 * X i := by
  rw [exampleQuadric_val, map_sum, Finset.sum_eq_single i]
  · simp [pderiv_pow, pderiv_X]
  · intro j _ hj
    simp [pderiv_pow, pderiv_X, hj, Ne.symm hj]
  · simp

private theorem cubicDerivative (k : Type u) [Field k] (i : Fin 6) :
    pderiv i (exampleCubic k).val = if i = 0 then 0 else 3 * X i ^ 2 := by
  classical
  change pderiv i (∑ j : Fin 6, if j = 0 then 0 else X j ^ 3) = _
  rw [map_sum, Finset.sum_eq_single i]
  · by_cases hi : i = 0 <;> simp [hi, pderiv_pow, pderiv_X]
  · intro j _ hj
    by_cases hz : j = 0 <;> simp [hz, pderiv_pow, pderiv_X, hj, Ne.symm hj]
  · simp

private theorem example_chart_minor {k K : Type u} [Field k] [CommRing K] [IsDomain K]
    [CharZero K] (j : Fin 6) (φ : MvPolynomial (Fin 5) k →+* K) :
    let F := exampleQuadric k
    let G := exampleCubic k
    let δ := dehomCoeff k j
    let v : Fin 2 → MvPolynomial (Fin 5) k := ![δ F, δ G]
    φ (v 0) = 0 → φ (v 1) = 0 →
      ∃ e : Fin 2 ↪ Fin 5, φ (pderiv (e 0) (v 0) * pderiv (e 1) (v 1) -
        pderiv (e 0) (v 1) * pderiv (e 1) (v 0)) ≠ 0 := by
  classical
  intro F G δ v first second
  let σ : MvPolynomial (Fin 6) k →+* K := φ.comp δ
  let x (i : Fin 6) := σ (X i)
  have hf : ∑ i, x i ^ 2 = 0 := by
    change σ (exampleQuadric k).val = 0 at first
    rw [exampleQuadric_val, map_sum] at first
    simpa only [x, map_pow] using first
  have hg : ∑ i, (if i = 0 then 0 else x i ^ 3) = 0 := by
    change σ (∑ i : Fin 6, if i = 0 then 0 else X i ^ 3) = 0 at second
    rw [map_sum] at second
    convert second using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0 <;> simp [hi, x]
  have hj : x j ≠ 0 := by
    change φ (dehomCoeff k j (X j)) ≠ 0
    rw [dehomCoeff_X_self, map_one]
    exact one_ne_zero
  obtain ⟨p, t, hp, ht, hpt, hn⟩ := example_affine_minor x j hj hf hg
  obtain ⟨b, rfl⟩ := (Fin.eq_self_or_eq_succAbove j p).resolve_left hp
  obtain ⟨c, rfl⟩ := (Fin.eq_self_or_eq_succAbove j t).resolve_left ht
  have bc : b ≠ c := fun eq => hpt (congrArg j.succAbove eq)
  let e : Fin 2 ↪ Fin 5 := ⟨![b,c], by
    intro l m h
    fin_cases l <;> fin_cases m <;> first | rfl | exact (bc h).elim | exact (bc h.symm).elim⟩
  have dF (l : Fin 5) : φ (pderiv l (δ F)) = 2 * x (j.succAbove l) := by
    change φ (pderiv l (dehomCoeff k j (exampleQuadric k).val)) = _
    rw [pderiv_dehomCoeff, quadricDerivative]
    change σ (2 * X _) = _
    simp only [map_mul, map_ofNat]; rfl
  have dG (l : Fin 5) : φ (pderiv l (δ G)) =
      if j.succAbove l = 0 then 0 else 3 * x (j.succAbove l) ^ 2 := by
    change φ (pderiv l (dehomCoeff k j (exampleCubic k).val)) = _
    rw [pderiv_dehomCoeff, cubicDerivative]
    change σ (if j.succAbove l = 0 then 0 else 3 * X (j.succAbove l) ^ 2) = _
    by_cases e : j.succAbove l = 0
    · simp only [if_pos e,map_zero]
    · simp only [if_neg e,map_mul,map_pow,map_ofNat,x]
  refine ⟨e, fun zero => hn ?_⟩
  change φ (pderiv b (δ F) * pderiv c (δ G) - pderiv b (δ G) * pderiv c (δ F)) = 0 at zero
  simpa only [map_sub, map_mul, dF, dG] using zero

private theorem example_chart_smooth (k : Type u) [Field k] [CharZero k] (j : Fin 6) :
    let F := exampleQuadric k
    let G := exampleCubic k
    Algebra.Smooth k (MvPolynomial (Fin 5) k ⧸ Ideal.span
      (Set.range ![dehomCoeff k j F, dehomCoeff k j G])) := by
  classical
  intro F G
  let v : Fin 2 → MvPolynomial (Fin 5) k := ![dehomCoeff k j F, dehomCoeff k j G]
  let I := Ideal.span (Set.range v)
  apply smooth_quotient_of_two_jacobian_minors v
  intro q
  let K := (MvPolynomial (Fin 5) k ⧸ I) ⧸ q.asIdeal
  let φ : MvPolynomial (Fin 5) k →+* K := (Ideal.Quotient.mk q.asIdeal).comp (Ideal.Quotient.mk I)
  letI : CharZero K := charZero_of_injective_ringHom (φ.comp C).injective
  have hv (l : Fin 2) : φ (v l) = 0 := by
    change Ideal.Quotient.mk q.asIdeal (Ideal.Quotient.mk I (v l)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l)), map_zero]
  have minor : φ (v 0) = 0 → φ (v 1) = 0 →
      ∃ e : Fin 2 ↪ Fin 5, φ (pderiv (e 0) (v 0) * pderiv (e 1) (v 1) -
        pderiv (e 0) (v 1) * pderiv (e 1) (v 0)) ≠ 0 :=
    example_chart_minor (k := k) (K := K) (j := j) (φ := φ)
  obtain ⟨e, he⟩ := minor (hv 0) (hv 1)
  exact ⟨e, fun h => he (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩

/-- The specific regular intersection is smooth on all six standard charts over k. -/
theorem example_smooth (k : Type u) [Field k] [CharZero k] :
    Smooth ((pairIdeal (exampleQuadric k) (exampleCubic k)).subschemeι ≫ projToSpecCoeff k 5) :=
  Family.pair_smooth_of_chart_quotients (exampleQuadric k) (exampleCubic k) (example_chart_smooth k)

end FanoThreefolds.PanelE.GenusFour

end

section

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.GenusFour
universe u
noncomputable section

/-- Restrict to the line (T,1,0,0,0,0), treating T as a variable. -/
def linePolynomial {R : Type u} [CommRing R] (p : MvPolynomial (Fin 6) R) : Polynomial R :=
  (finSuccEquiv R 5 p).map (eval (Pi.single (0 : Fin 5) (1 : R)))

/-- A nonzero value certifies a proper intersection on the original P⁵.
The resultant uses fixed bounds 2 and 3 even if the restricted cubic drops in degree. -/
def regularCoefficient {R : Type u} [CommRing R] (q f : MvPolynomial (Fin 6) R) : R :=
  (linePolynomial q).coeff 2 * (linePolynomial q).resultant (linePolynomial f) 2 3

private theorem degree_bound {k : Type u} [Field k] {d : ℕ} (f : polyGrading k 5 d) :
    (finSuccEquiv k 5 f.val).natDegree ≤ d := by
  by_cases e : f.val = 0
  · simp [e]
  · calc
      _ = f.val.degreeOf 0 := natDegree_finSuccEquiv _
      _ ≤ f.val.totalDegree := degreeOf_le_totalDegree _ _
      _ = d := f.property.totalDegree e

/-- A genuine principal-open certificate for regularity; it does not
require or imply that the containing quadric is smooth. -/
theorem regularPair_of_regularCoefficient_ne_zero {k : Type u} [Field k]
    (q : polyGrading k 5 2) (f : polyGrading k 5 3)
    (nz : regularCoefficient q.val f.val ≠ 0) : RegularPair q f := by
  let e := finSuccEquiv k 5
  let ψ := MvPolynomial.eval (Pi.single (0 : Fin 5) (1 : k))
  let Q := e q.val
  let F := e f.val
  have h := mul_ne_zero_iff.mp nz
  have cne : Q.coeff 2 ≠ 0 := by
    intro zero
    apply h.1
    change (Q.map ψ).coeff 2 = 0
    rw [Polynomial.coeff_map, zero, map_zero]
  have qnz : q.val ≠ 0 := fun zero => cne (by simp [Q, e, zero])
  have qdeg : Q.natDegree = 2 :=
    le_antisymm (degree_bound q) (Polynomial.le_natDegree_of_ne_zero cne)
  have cdeg : (Q.coeff 2).totalDegree = 0 := by
    have d := totalDegree_coeff_finSuccEquiv_add_le q.val 2 cne
    change (Q.coeff 2).totalDegree + 2 ≤ q.val.totalDegree at d
    rw [q.property.totalDegree qnz] at d
    omega
  have ceq := totalDegree_eq_zero_iff_eq_C.mp cdeg
  have cunit : IsUnit (Q.coeff 2) := by
    have cn : (Q.coeff 2).coeff 0 ≠ 0 := fun z => cne (ceq.trans (by simp [z]))
    rw [ceq]
    exact (isUnit_iff_ne_zero.mpr cn).map MvPolynomial.C
  have qlead : IsUnit Q.leadingCoeff := by rwa [← Polynomial.coeff_natDegree, qdeg]
  have res : Q.resultant F 2 3 ≠ 0 := by
    intro z
    apply h.2
    change (Q.map ψ).resultant (F.map ψ) 2 3 = 0
    rw [Polynomial.resultant_map_map, z, map_zero]
  obtain ⟨a,b,_,_,bez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant Q F
    (degree_bound q) (degree_bound f) (Or.inl (by decide))
  apply regularPair_of_relPrime q f qnz
  intro v vq vf
  have vq' : e v ∣ Q := map_dvd e vq
  have vf' : e v ∣ F := map_dvd e vf
  have bc : e v ∣ Polynomial.C (Q.resultant F 2 3) := by
    rw [← bez]
    exact dvd_add (dvd_mul_of_dvd_left vq' _) (dvd_mul_of_dvd_left vf' _)
  have zero : (e v).natDegree ≤ 0 := by
    simpa using Polynomial.natDegree_le_of_dvd bc (Polynomial.C_ne_zero.mpr res)
  have vc := Polynomial.eq_C_of_natDegree_le_zero zero
  have unit := isUnit_of_dvd_unit (Polynomial.leadingCoeff_dvd_leadingCoeff vq') qlead
  rw [vc, Polynomial.leadingCoeff_C] at unit
  have vu : IsUnit (e v) := by rw [vc]; exact unit.map Polynomial.C
  simpa using vu.map e.symm.toRingHom

end
end FanoThreefolds.PanelE.GenusFour

end

section

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.GenusFour
universe u
noncomputable section

private def lineHom (R : Type u) [CommRing R] :
    MvPolynomial (Fin 6) R →+* Polynomial R :=
  (Polynomial.mapRingHom (eval (Pi.single (0 : Fin 5) (1 : R)))).comp
    (finSuccEquiv R 5).toRingHom

private theorem line_C {R : Type u} [CommRing R] (c : R) :
    lineHom R (C c) = Polynomial.C c := by
  simp [lineHom,finSuccEquiv_apply]

private theorem line_X_zero {R : Type u} [CommRing R] :
    lineHom R (X 0) = Polynomial.X := by
  simp [lineHom,finSuccEquiv_X_zero]

private theorem line_X_succ {R : Type u} [CommRing R] (i : Fin 5) :
    lineHom R (X i.succ) = if i = 0 then 1 else 0 := by
  change ((finSuccEquiv R 5) (X i.succ)).map (eval (Pi.single (0 : Fin 5) (1 : R))) = _
  rw [finSuccEquiv_X_succ,Polynomial.map_C,eval_X]
  by_cases e : i = 0
  · rw [e]; simp
  · simp [Pi.single_apply,e,Ne.symm e]

theorem linePolynomial_map {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (p : MvPolynomial (Fin 6) R) :
    linePolynomial (MvPolynomial.map h p) = (linePolynomial p).map h := by
  have eq : (lineHom S).comp (MvPolynomial.map h) =
      (Polynomial.mapRingHom h).comp (lineHom R) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [line_C]
    · intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · simp [line_X_zero]
      · change lineHom S (MvPolynomial.map h (X l.succ)) = (lineHom R (X l.succ)).map h
        rw [MvPolynomial.map_X,line_X_succ,line_X_succ]
        by_cases e : l = 0 <;> simp [e]
  exact DFunLike.congr_fun eq p

theorem regularCoefficient_map {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (q f : MvPolynomial (Fin 6) R) :
    regularCoefficient (MvPolynomial.map h q) (MvPolynomial.map h f) = h (regularCoefficient q f) := by
  unfold regularCoefficient
  rw [linePolynomial_map h q,linePolynomial_map h f,Polynomial.coeff_map,
    Polynomial.resultant_map_map,map_mul]

theorem example_regularCoefficient (k : Type u) [Field k] :
    regularCoefficient (exampleQuadric k).val (exampleCubic k).val = 1 := by
  have qline : linePolynomial (exampleQuadric k).val = Polynomial.X ^ 2 + 1 := by
    change lineHom k (exampleQuadric k).val = _
    rw [exampleQuadric_val,map_sum,Fin.sum_univ_succ]
    simp only [map_pow,line_X_zero,line_X_succ]
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have cline : linePolynomial (exampleCubic k).val = 1 := by
    change lineHom k (exampleCubic k).val = _
    rw [exampleCubic_val,map_sum,Finset.sum_eq_single (0 : Fin 5)]
    · rw [map_pow,line_X_succ]; simp
    · intro i _ hi
      simp [map_pow,line_X_succ,hi]
    · simp
  rw [regularCoefficient,qline,cline]
  change _ * Polynomial.resultant _ (Polynomial.C (1 : k)) 2 3 = 1
  rw [Polynomial.resultant_C_right]
  norm_num [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_one]

end
end FanoThreefolds.PanelE.GenusFour

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projToSpecCoeff_eq_projModelToSpec)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

namespace FanoThreefolds.PanelE.GenusFour.Family
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

def mapEquation {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) {d : ℕ}
    (q : polyGrading R 5 d) : polyGrading S 5 d :=
  ⟨MvPolynomial.map h q.val, (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 q.property).map h)⟩

theorem relativeAmbientSquare {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) :
    IsPullback (projModelMap 5 h) (projToSpecCoeff S 5) (projToSpecCoeff R 5)
      (Spec.map (CommRingCat.ofHom h)) := by
  rw [projToSpecCoeff_eq_projModelToSpec,projToSpecCoeff_eq_projModelToSpec]
  exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec R S 5 h).flip

theorem squareOfComap {X Y : Scheme.{u}} (h : X ⟶ Y) (I : Y.IdealSheafData)
    (J : X.IdealSheafData) (eqn : I.comap h = J) :
    ∃ v : J.subscheme ⟶ I.subscheme, IsPullback v J.subschemeι I.subschemeι h := by
  subst J
  let v := Scheme.IdealSheafData.subschemeMap _ _ h (I.le_map_comap h)
  exact ⟨v,(IsPullback.of_iso_pullback ⟨by simp [v]⟩ (I.comapIso h)
    (I.comapIso_hom_fst h) (I.comapIso_hom_snd h)).flip⟩

private theorem cartierTransfer {X Y Z : Scheme.{u}} (I : Z.IdealSheafData)
    (e : X ≅ Y) (f : Y ⟶ Z) (g : X ⟶ Z) (tri : e.hom ≫ f = g)
    (J : Y.IdealSheafData) (hj : I.comap f = J) (hc : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g) := by
  rw [← tri, I.comap_comp e.hom f, hj]
  exact Stacks.Divisors.isPullbackDefined_of_flat e.hom J hc

private theorem equationPrincipal {R : Type u} [CommRing R] {d : ℕ} (f : polyGrading R 5 d) :
    Stacks.Divisors.IsLocallyPrincipal (ringEquationIdeal f) := by
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading R 5) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 5) (d : ℤ)
  exact AlgebraicGeometry.isLocallyPrincipal_zeroScheme _ _ _

/-- Over any noetherian coefficient ring on which the fixed resultant
certificate is a unit, the quadric and the cubic on it are relatively Cartier. -/
theorem relativeCuts {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q : polyGrading R 5 2) (c : polyGrading R 5 3) (unit : IsUnit (regularCoefficient q.val c.val)) :
    let p := projToSpecCoeff R 5
    let Q := ringEquationIdeal q
    Stacks.Divisors.IsRelativeEffectiveCartierDivisor p Q ∧
      Stacks.Divisors.IsRelativeEffectiveCartierDivisor (Q.subschemeι ≫ p)
        ((ringEquationIdeal c).comap Q.subschemeι) := by
  intro p Q
  letI : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R 5
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading R 5)) :=
    LocallyOfFiniteType.isLocallyNoetherian p
  have reg {K : Type u} [Field K] (h : R →+* K) :
      RegularPair (mapEquation h q) (mapEquation h c) :=
    regularPair_of_regularCoefficient_ne_zero _ _ (by
      change regularCoefficient (MvPolynomial.map h q.val) (MvPolynomial.map h c.val) ≠ 0
      rw [regularCoefficient_map]
      exact (unit.map h).ne_zero)
  have first : Stacks.Divisors.IsRelativeEffectiveCartierDivisor p Q := by
    refine Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres p Q
      (equationPrincipal q) ?_
    intro a
    let K := (Spec (.of R)).residueField a
    let h : R →+* K := (Spec.preimage ((Spec (.of R)).fromSpecResidueField a)).hom
    have sq : IsPullback (projModelMap 5 h) (projToSpecCoeff K 5) p
        ((Spec (.of R)).fromSpecResidueField a) := by
      have eq : Spec.map (CommRingCat.ofHom h) = (Spec (.of R)).fromSpecResidueField a := Spec.map_preimage _
      exact eq ▸ relativeAmbientSquare h
    exact cartierTransfer Q sq.isoPullback.symm (projModelMap 5 h) (p.fiberι a)
      sq.isoPullback_inv_fst (ringEquationIdeal (mapEquation h q))
      (comap_ringEquationIdeal h _ _ rfl)
      (quadrics_first_cartier (mapEquation h q) (quadric_ne_zero (reg h)))
  let s := Q.subschemeι ≫ p
  let D := (ringEquationIdeal c).comap Q.subschemeι
  letI : Flat s := first.2
  letI : LocallyOfFinitePresentation s := inferInstanceAs (LocallyOfFinitePresentation (Q.subschemeι ≫ p))
  refine ⟨first,Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres
    s D ?_ ?_⟩
  · exact Stacks.Divisors.isLocallyPrincipal_comap Q.subschemeι _ (equationPrincipal c)
  · intro a
    let K := (Spec (.of R)).residueField a
    let h : R →+* K := (Spec.preimage ((Spec (.of R)).fromSpecResidueField a)).hom
    let q' := mapEquation h q
    let c' := mapEquation h c
    let Q' := ringEquationIdeal q'
    have ambient : IsPullback (projModelMap 5 h) (projToSpecCoeff K 5) p
        ((Spec (.of R)).fromSpecResidueField a) := by
      have eq : Spec.map (CommRingCat.ofHom h) = (Spec (.of R)).fromSpecResidueField a := Spec.map_preimage _
      exact eq ▸ relativeAmbientSquare h
    obtain ⟨w,hs⟩ := squareOfComap (projModelMap 5 h) Q Q' (comap_ringEquationIdeal h _ _ rfl)
    have outer := hs.paste_vert ambient
    have pull : D.comap w = (ringEquationIdeal c').comap Q'.subschemeι := by
      change ((ringEquationIdeal c).comap Q.subschemeι).comap w = _
      rw [← Scheme.IdealSheafData.comap_comp, hs.w, Scheme.IdealSheafData.comap_comp,
        comap_ringEquationIdeal h c c' rfl]
    exact cartierTransfer D outer.isoPullback.symm w (s.fiberι a) outer.isoPullback_inv_fst
      ((ringEquationIdeal c').comap Q'.subschemeι) pull (cubicCut_cartier q' c' (reg h))

end
end FanoThreefolds.PanelE.GenusFour.Family

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap)

namespace FanoThreefolds.PanelE.GenusFour.Family
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

abbrev ambientPair {R : Type u} [CommRing R] (q : polyGrading R 5 2) (c : polyGrading R 5 3) :=
  ringEquationIdeal q ⊔ ringEquationIdeal c
abbrev pairProjection {R : Type u} [CommRing R] (q : polyGrading R 5 2) (c : polyGrading R 5 3) :=
  (ambientPair q c).subschemeι ≫ projToSpecCoeff R 5

theorem pairProjection_proper {R : Type u} [CommRing R]
    (q : polyGrading R 5 2) (c : polyGrading R 5 3) : IsProper (pairProjection q c) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R 5
  exact inferInstanceAs (IsProper ((ambientPair q c).subschemeι ≫ projToSpecCoeff R 5))

theorem pairProjection_lfp {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q : polyGrading R 5 2) (c : polyGrading R 5 3) : LocallyOfFinitePresentation (pairProjection q c) := by
  letI : Smooth (projToSpecCoeff R 5) := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R 5
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading R 5)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff R 5)
  exact inferInstanceAs (LocallyOfFinitePresentation ((ambientPair q c).subschemeι ≫ projToSpecCoeff R 5))

attribute [local instance] pairProjection_proper pairProjection_lfp

theorem pairBaseChange {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (q : polyGrading R 5 2) (c : polyGrading R 5 3)
    (q' : polyGrading S 5 2) (c' : polyGrading S 5 3)
    (eq : MvPolynomial.map h q.val = q'.val) (ec : MvPolynomial.map h c.val = c'.val) :
    ∃ g : (ambientPair q' c').subscheme ⟶ (ambientPair q c).subscheme,
      IsPullback g (pairProjection q' c') (pairProjection q c) (Spec.map (CommRingCat.ofHom h)) := by
  have ideals : (ambientPair q c).comap (projModelMap 5 h) = ambientPair q' c' := by
    change (ringEquationIdeal q ⊔ ringEquationIdeal c).comap _ = _
    rw [Scheme.IdealSheafData.comap_sup,comap_ringEquationIdeal h q q' eq,comap_ringEquationIdeal h c c' ec]
  obtain ⟨g,hs⟩ := squareOfComap _ _ _ ideals
  exact ⟨g,hs.paste_vert (relativeAmbientSquare h)⟩

private theorem flatDimensionCongr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] {n : ℕ} (e : f = g)
    (flat : Flat f) (dim : RelativeDimension f n) : Flat g ∧ RelativeDimension g n := by
  cases e
  exact ⟨flat,dim⟩

theorem flat_relativeDimension_of_regularCoefficient_unit {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q : polyGrading R 5 2) (c : polyGrading R 5 3) (unit : IsUnit (regularCoefficient q.val c.val)) :
    Flat (pairProjection q c) ∧ RelativeDimension (pairProjection q c) 3 := by
  let p := projToSpecCoeff R 5
  let Q := ringEquationIdeal q
  let D := (ringEquationIdeal c).comap Q.subschemeι
  let J := ambientPair q c
  let i := D.subschemeι ≫ Q.subschemeι
  letI : SmoothOfRelativeDimension 5 p := Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff R 5
  letI : Smooth p := SmoothOfRelativeDimension.smooth 5 p
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading R 5)) :=
    LocallyOfFiniteType.isLocallyNoetherian p
  have dimP : RelativeDimension p 5 := relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp)
    (fun x => fiberDimensionAt_eq_of_smoothOfRelativeDimension p 5 x)
  obtain ⟨rq,rc⟩ := relativeCuts q c unit
  have dimQ := relativeDimension_of_isRelativeEffectiveCartierDivisor p 4 dimP Q rq
  have dimD := relativeDimension_of_isRelativeEffectiveCartierDivisor (Q.subschemeι ≫ p) 3 dimQ D rc
  letI : Flat (D.subschemeι ≫ Q.subschemeι ≫ p) := rc.2
  have ki : i.ker = J := by
    change (((ringEquationIdeal c).comap Q.subschemeι).subschemeι ≫ Q.subschemeι).ker = Q ⊔ ringEquationIdeal c
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Stacks.IdealSheaf.map_comap_of_isClosedImmersion,Scheme.IdealSheafData.ker_subschemeι,sup_comm]
  have both := ki.trans (Scheme.IdealSheafData.ker_subschemeι J).symm
  let lift := IsClosedImmersion.lift i J.subschemeι both.le
  letI : IsIso lift := IsClosedImmersion.isIso_lift i J.subschemeι both
  have tr : lift ≫ D.subschemeι ≫ Q.subschemeι ≫ p = pairProjection q c := calc
    _ = (lift ≫ i) ≫ p := by simp [i]
    _ = _ := congrArg (fun a => a ≫ p) (IsClosedImmersion.lift_fac i J.subschemeι both.le)
  exact flatDimensionCongr tr inferInstance (RelativeDimension.comp_isOpenImmersion lift _ dimD)

theorem smoothDimension_good {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q : polyGrading R 5 2) (c : polyGrading R 5 3) (unit : IsUnit (regularCoefficient q.val c.val)) :
    let f := pairProjection q c
    SmoothOfRelativeDimension 3 (f ∣_ SexticParameters.fullSmoothOpen f) := by
  intro f
  let U := SexticParameters.fullSmoothOpen f
  have dim := (flat_relativeDimension_of_regularCoefficient_unit q c unit).2
  have loc := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (isPullback_morphismRestrict f U).flip (Or.inr (inferInstance : Flat U.ι))
  letI : Smooth (f ∣_ U) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,loc]
    apply top_le_iff.mp
    intro x _
    change x.1 ∈ f.smoothLocus
    by_contra h
    exact x.2 ⟨x.1,h,rfl⟩
  apply Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq (f ∣_ U) 3
  intro z
  rw [fiberDimensionAt_eq_of_open_square (f ⁻¹ᵁ U).ι f (f ∣_ U) U.ι (morphismRestrict_ι f U).symm z]
  exact topologicalKrullDimAt_fiber_eq_of_relativeDimension f ⊤ 3
    (RelativeDimension.comp_isOpenImmersion (⊤ : (ambientPair q c).subscheme.Opens).ι f dim) _ trivial

end
end FanoThreefolds.PanelE.GenusFour.Family

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

namespace FanoThreefolds.PanelE.GenusFour.Family
universe u
attribute [local instance] MvPolynomial.gradedAlgebra pairProjection_proper pairProjection_lfp
noncomputable section
variable (k : Type u) [Field k]

def denominator : Coeff k :=
  regularCoefficient (universalForm k 2 Sum.inl).val (universalForm k 3 Sum.inr).val
abbrev ChartRing := Localization.Away (denominator k)
abbrev chartMap : Spec (.of (ChartRing k)) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (algebraMap (Coeff k) (ChartRing k)))
abbrev chartQuadric := mapEquation (algebraMap (Coeff k) (ChartRing k)) (universalForm k 2 Sum.inl)
abbrev chartCubic := mapEquation (algebraMap (Coeff k) (ChartRing k)) (universalForm k 3 Sum.inr)
abbrev chartProjection := pairProjection (chartQuadric k) (chartCubic k)
abbrev chartSmoothOpen := SexticParameters.fullSmoothOpen (chartProjection k)

def goodOpen : (Space k).Opens := ((chartSmoothOpen k).ι ≫ chartMap k).opensRange

theorem chartUnit : IsUnit (regularCoefficient (chartQuadric k).val (chartCubic k).val) := by
  change IsUnit (regularCoefficient (MvPolynomial.map _ _) (MvPolynomial.map _ _))
  rw [regularCoefficient_map]
  exact IsLocalization.Away.algebraMap_isUnit (denominator k)

theorem goodOpen_relativeSmooth :
    SmoothOfRelativeDimension 3 (familyMap k ∣_ goodOpen k) := by
  let α := chartMap k
  let f := familyMap k
  let h := chartProjection k
  let V := chartSmoothOpen k
  obtain ⟨v,sq⟩ := pairBaseChange (algebraMap (Coeff k) (ChartRing k))
    (universalForm k 2 Sum.inl) (universalForm k 3 Sum.inr) (chartQuadric k) (chartCubic k) rfl rfl
  have s : IsPullback ((h ⁻¹ᵁ V).ι ≫ v) (h ∣_ V) f (V.ι ≫ α) :=
    (isPullback_morphismRestrict h V).flip.paste_horiz sq
  let P : MorphismProperty Scheme.{u} := @SmoothOfRelativeDimension 3
  have localSmooth : P (h ∣_ V) :=
    smoothDimension_good _ _ (chartUnit k)
  have pulled : P (pullback.snd f (V.ι ≫ α)) := by
    have transported : P (s.isoPullback.inv ≫ (h ∣_ V)) :=
      (P.cancel_left_of_respectsIso s.isoPullback.inv (h ∣_ V)).mpr localSmooth
    exact (congrArg (fun m : pullback f (V.ι ≫ α) ⟶ _ => P m)
      s.isoPullback_inv_snd).mp transported
  exact (P.arrow_mk_iso_iff (morphismRestrictOpensRange f (V.ι ≫ α))).mpr pulled

variable {K : Type u} [Field K] [Algebra k K]

theorem specialized_denominator (q : polyGrading K 5 2) (c : polyGrading K 5 3) :
    specialize k q c (denominator k) = regularCoefficient q.val c.val := by
  obtain ⟨a,b⟩ := specialize_forms k q c
  unfold denominator
  rw [← regularCoefficient_map,a,b]

private theorem unitOfMem (q : polyGrading K 5 2) (c : polyGrading K 5 3)
    (mem : point k q c (IsLocalRing.closedPoint K) ∈ goodOpen k) :
    IsUnit (specialize k q c (denominator k)) := by
  obtain ⟨y,hy⟩ := mem
  have inz : point k q c (IsLocalRing.closedPoint K) ∈ (chartMap k).opensRange :=
    ⟨(chartSmoothOpen k).ι y,hy⟩
  change point k q c (IsLocalRing.closedPoint K) ∈
    (Spec.map (CommRingCat.ofHom (algebraMap (Coeff k) (ChartRing k)))).opensRange at inz
  rw [Scheme.Hom.opensRange_localizationAway (R := .of (Coeff k)) (denominator k)] at inz
  change specialize k q c (denominator k) ∉ IsLocalRing.maximalIdeal K at inz
  exact isUnit_iff_ne_zero.mpr (by simpa only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] using inz)

/-- On the resultant chart, the projective family's parameter open checks smoothness
of the actual intersection, even if the original projective quadric was singular. -/
theorem point_mem_iff (q : polyGrading K 5 2) (c : polyGrading K 5 3)
    (unit : IsUnit (specialize k q c (denominator k))) :
    point k q c (IsLocalRing.closedPoint K) ∈ goodOpen k ↔ Smooth (pairProjection q c) := by
  let θ : ChartRing k →+* K := IsLocalization.Away.lift (denominator k) unit
  let a := Spec.map (CommRingCat.ofHom θ)
  let α := chartMap k
  let V := chartSmoothOpen k
  have comp : θ.comp (algebraMap (Coeff k) (ChartRing k)) = specialize k q c :=
    IsLocalization.Away.lift_comp (denominator k) unit
  have tri : a ≫ α = point k q c := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg (fun h : Coeff k →+* K => Spec.map (CommRingCat.ofHom h)) comp
  have eqs := specialize_forms k q c
  have ma : MvPolynomial.map θ (chartQuadric k).val = q.val := by
    change MvPolynomial.map θ (MvPolynomial.map _ _) = _
    rw [MvPolynomial.map_map,comp,eqs.1]
  have mb : MvPolynomial.map θ (chartCubic k).val = c.val := by
    change MvPolynomial.map θ (MvPolynomial.map _ _) = _
    rw [MvPolynomial.map_map,comp,eqs.2]
  obtain ⟨t,sq⟩ := pairBaseChange θ (chartQuadric k) (chartCubic k) q c ma mb
  letI : Flat (chartProjection k) := (flat_relativeDimension_of_regularCoefficient_unit _ _ (chartUnit k)).1
  have loc := SexticParameters.smoothOpen_field_fibre (chartProjection k) a t (pairProjection q c) sq
  rw [← loc, ← tri]
  change α (a (IsLocalRing.closedPoint K)) ∈ Set.range (fun z : V => α (V.ι z)) ↔ _
  constructor
  · rintro ⟨z,hz⟩
    have eq := α.isOpenEmbedding.injective hz
    exact eq ▸ z.property
  · intro hx
    exact ⟨⟨a (IsLocalRing.closedPoint K),hx⟩,rfl⟩

theorem locusStatement_proved : LocusStatement.{u} := by
  refine ⟨coefficient_counts.1,coefficient_counts.2,?_⟩
  intro k _ _ _
  refine ⟨goodOpen k,?_,?_,goodOpen_relativeSmooth k,?_⟩
  · let q := exampleQuadric k
    let c := exampleCubic k
    have unit : IsUnit (specialize k q c (denominator k)) := by
      rw [specialized_denominator,example_regularCoefficient]
      exact isUnit_one
    exact ⟨q,c,exampleQuadric_val k,exampleCubic_val k,(point_mem_iff k q c unit).mpr (example_smooth k)⟩
  · letI : IsProper (familyMap k) := pairProjection_proper _ _
    infer_instance
  · intro K _ _ q c
    refine ⟨fiberComparison_proved k q c,?_⟩
    intro mem
    have unit := unitOfMem k q c mem
    have smooth := (point_mem_iff k q c unit).mp mem
    have reg := regularPair_of_regularCoefficient_ne_zero q c ((specialized_denominator k q c) ▸ unit.ne_zero)
    let j := (pairIdeal q c).subschemeι
    let s := j ≫ projToSpecCoeff K 5
    letI : Smooth s := smooth
    have ker := Scheme.IdealSheafData.ker_subschemeι (pairIdeal q c)
    obtain ⟨variety,int,dim⟩ := modelGeometry j q c reg ker smooth
    letI : IsProjectiveVariety K s := variety
    letI : IsIntegral (pairIdeal q c).subscheme := int
    refine ⟨reg,inferInstance,MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim,?_⟩
    intro _
    letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact modelStatement_proved K _ j q c reg ker smooth

end
end FanoThreefolds.PanelE.GenusFour.Family

end

