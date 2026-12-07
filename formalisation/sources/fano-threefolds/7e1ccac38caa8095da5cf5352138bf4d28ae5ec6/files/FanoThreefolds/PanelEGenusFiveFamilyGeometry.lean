import FanoThreefolds.QuadricsDiagonalSmooth
import FanoThreefolds.PanelEGenusFiveTarget
import FanoThreefolds.PanelEGenusFourFamily
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import FanoThreefolds.PanelEGenusFiveJacobianCriterion

section

open scoped BigOperators

namespace FanoThreefolds.PanelE.GenusFive

/-- The first three moments of the squared coordinates vanish. The
quadratic polynomial with roots at any two prescribed indices then
detects a fourth nonzero coordinate, including over residue domains. -/
theorem threeQuadrics_minor_coordinates {K : Type*} [CommRing K] [IsDomain K]
    (a x : Fin 7 → K) (distinct : Function.Injective a)
    (h₀ : ∑ i, x i ^ 2 = 0) (h₁ : ∑ i, a i * x i ^ 2 = 0)
    (h₂ : ∑ i, (a i)^2 * x i ^ 2 = 0) (j : Fin 7) (hj : x j ≠ 0) :
    ∃ p q r : Fin 7, p ≠ j ∧ q ≠ j ∧ r ≠ j ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      (a q - a p) * (a r - a p) * (a r - a q) * x p * x q * x r ≠ 0 := by
  classical
  have avoid (p q : Fin 7) (hp : p ≠ j) (hq : q ≠ j) :
      ∃ i, i ≠ j ∧ i ≠ p ∧ i ≠ q ∧ x i ≠ 0 := by
    by_contra! none
    have vanish : ∑ i, (a i-a p)*(a i-a q)*(x i)^2 = 0 := calc
      _ = (∑ i, (a i)^2*(x i)^2) - (a p+a q)*(∑ i, a i*(x i)^2) +
            (a p*a q)*(∑ i, (x i)^2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [h₀,h₁,h₂]; ring
    rw [Finset.sum_eq_single j (fun i _ hij => by
      by_cases hip : i = p
      · simp [hip]
      by_cases hiq : i = q
      · simp [hiq]
      simp [none i hij hip hiq]) (by simp)] at vanish
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (distinct.ne hp.symm))
      (sub_ne_zero.mpr (distinct.ne hq.symm))) (pow_ne_zero 2 hj)) vanish
  let seed := j.succAbove 0
  have hs : seed ≠ j := Fin.succAbove_ne _ _
  obtain ⟨p,hp,_,_,hxp⟩ := avoid seed seed hs hs
  obtain ⟨q,hq,hqp,_,hxq⟩ := avoid p p hp hp
  obtain ⟨r,hr,hrp,hrq,hxr⟩ := avoid p q hp hq
  refine ⟨p,q,r,hp,hq,hr,hqp.symm,hrp.symm,hrq.symm,?_⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (distinct.ne hqp)) (sub_ne_zero.mpr (distinct.ne hrp)))
    (sub_ne_zero.mpr (distinct.ne hrq))) hxp) hxq) hxr

end FanoThreefolds.PanelE.GenusFive

end

section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport projToSpecCoeff_eq_projModelToSpec)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.GenusFive.Family
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem coefficient_counts : Fintype.card (Exponents 2) = 28 ∧ Fintype.card Index = 84 := by
  classical
  have h : Fintype.card (Exponents 2) = 28 := by
    simp only [Exponents, Stacks.UniversalForms.Exponents, Fintype.card_coe,
      Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
    decide
  exact ⟨h,by rw [show Fintype.card Index = 3 * Fintype.card (Exponents 2) by simp [Index],h]⟩

private theorem reconstruct {K : Type u} [Field K] {d : ℕ} (g : polyGrading K 6 d) :
    ∑ a : Exponents d, MvPolynomial.monomial a.val (g.val.coeff a.val) = g.val := by
  classical
  rw [Finset.sum_coe_sort (Stacks.UniversalForms.Exponents 6 d)
    (fun a => MvPolynomial.monomial a (g.val.coeff a))]
  conv_rhs => rw [g.val.as_sum]
  symm
  refine Finset.sum_subset (fun e he => ?_) (fun e _ he => ?_)
  · rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_,Finset.subset_univ _⟩
    rw [← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
    exact g.2 (MvPolynomial.mem_support_iff.mp he)
  · rw [MvPolynomial.notMem_support_iff.mp he,MvPolynomial.monomial_zero]

theorem specialize_form (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q r t : polyGrading K 6 2) (i : Fin 3) :
    MvPolynomial.map (specialize k q r t) (universalForm k i).val = (equationAt q r t i).val := by
  classical
  simpa only [universalForm,map_sum,MvPolynomial.map_monomial,specialize,MvPolynomial.eval₂Hom_X'] using
    reconstruct (equationAt q r t i)

theorem specialize_forms (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q r t : polyGrading K 6 2) :
    MvPolynomial.map (specialize k q r t) (universalForm k 0).val = q.val ∧
    MvPolynomial.map (specialize k q r t) (universalForm k 1).val = r.val ∧
    MvPolynomial.map (specialize k q r t) (universalForm k 2).val = t.val :=
  ⟨specialize_form k q r t 0,specialize_form k q r t 1,specialize_form k q r t 2⟩

private theorem ringLine (R : Type u) [CommRing R] (d : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading R 6)) (twistingSheaf (polyGrading R 6) d) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 6) d
attribute [local instance] ringLine

/-- Scheme-theoretic vanishing of a homogeneous equation commutes with any coefficient change. -/
theorem comap_ringEquationIdeal {R T : Type u} [CommRing R] [CommRing T] (h : R →+* T) {d : ℕ}
    (a : polyGrading R 6 d) (b : polyGrading T 6 d) (eqn : MvPolynomial.map h a.val = b.val) :
    (ringEquationIdeal a).comap (projModelMap 6 h) = ringEquationIdeal b := by
  let f := projModelMap 6 h
  let L : (AlgebraicGeometry.Proj (polyGrading R 6)).Modules := twistingSheaf (polyGrading R 6) (d : ℤ)
  let T' : (AlgebraicGeometry.Proj (polyGrading T 6)).Modules := twistingSheaf (polyGrading T 6) (d : ℤ)
  let e : (Scheme.Modules.pullback f).obj L ≅ T' := projModelTwistTransport 6 h d
  let z := degreeSection (polyGrading R 6) d a
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading T 6)) ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) = degreeSection (polyGrading T 6) d b := by
    refine (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L,⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans ?_
    exact (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection 6 h d a).trans
      (congrArg (degreeSection (polyGrading T 6) d) (Subtype.ext eqn))
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(T', ⊤) => zeroScheme (AlgebraicGeometry.Proj (polyGrading T 6)) T' w) transport))

theorem familyFiberComparison (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (q r t : polyGrading K 6 2) : FiberComparison k q r t := by
  let h := specialize k q r t
  let m := ambientMap k q r t
  let I := universalIdeal k
  let J := tripleIdeal q r t
  have ambient : IsPullback m (projToSpecCoeff K 6) (projToSpecCoeff (Coeff k) 6) (point k q r t) := by
    change IsPullback (projModelMap 6 h) (projToSpecCoeff K 6) (projToSpecCoeff (Coeff k) 6) _
    rw [projToSpecCoeff_eq_projModelToSpec,projToSpecCoeff_eq_projModelToSpec]
    exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec (Coeff k) K 6 h).flip
  have mapped := specialize_forms k q r t
  have eqn : I.comap m = J := by
    change (ringEquationIdeal (universalForm k 0) ⊔ ringEquationIdeal (universalForm k 1) ⊔
      ringEquationIdeal (universalForm k 2)).comap (projModelMap 6 h) =
      ringEquationIdeal q ⊔ ringEquationIdeal r ⊔ ringEquationIdeal t
    rw [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_sup, comap_ringEquationIdeal h _ q mapped.1,
      comap_ringEquationIdeal h _ r mapped.2.1, comap_ringEquationIdeal h _ t mapped.2.2]
  obtain ⟨f,square⟩ := GenusFour.Family.squareOfComap m I J eqn
  refine ⟨?_,f,square.paste_vert ambient,square.w,?_⟩
  · change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : k →+* K => Spec.map (CommRingCat.ofHom f))
    apply RingHom.ext
    intro x
    exact MvPolynomial.eval₂Hom_C _ _ _
  · let L := twistingSheaf (polyGrading (Coeff k) 6) (1 : ℤ)
    exact ⟨(Scheme.Modules.pullbackComp f I.subschemeι).app L ≪≫
      (Scheme.Modules.pullbackCongr square.w).app L ≪≫
      ((Scheme.Modules.pullbackComp J.subschemeι m).app L).symm ≪≫
      (Scheme.Modules.pullback J.subschemeι).mapIso (projModelTwistTransport 6 h 1)⟩

def mapEquation {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) {d : ℕ}
    (q : polyGrading R 6 d) : polyGrading S 6 d :=
  ⟨MvPolynomial.map h q.val, (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 q.property).map h)⟩

theorem relativeAmbientSquare {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) :
    IsPullback (projModelMap 6 h) (projToSpecCoeff S 6) (projToSpecCoeff R 6)
      (Spec.map (CommRingCat.ofHom h)) := by
  rw [projToSpecCoeff_eq_projModelToSpec,projToSpecCoeff_eq_projModelToSpec]
  exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec R S 6 h).flip

abbrev ambientTriple {R : Type u} [CommRing R] (q r t : polyGrading R 6 2) :=
  ringEquationIdeal q ⊔ ringEquationIdeal r ⊔ ringEquationIdeal t
abbrev tripleProjection {R : Type u} [CommRing R] (q r t : polyGrading R 6 2) :=
  (ambientTriple q r t).subschemeι ≫ projToSpecCoeff R 6

theorem tripleProjection_proper {R : Type u} [CommRing R]
    (q r t : polyGrading R 6 2) : IsProper (tripleProjection q r t) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R 6
  exact inferInstanceAs (IsProper ((ambientTriple q r t).subschemeι ≫ projToSpecCoeff R 6))

theorem tripleProjection_lfp {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q r t : polyGrading R 6 2) : LocallyOfFinitePresentation (tripleProjection q r t) := by
  letI : Smooth (projToSpecCoeff R 6) := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R 6
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading R 6)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff R 6)
  exact inferInstanceAs (LocallyOfFinitePresentation ((ambientTriple q r t).subschemeι ≫ projToSpecCoeff R 6))

attribute [local instance] tripleProjection_proper tripleProjection_lfp

theorem tripleBaseChange {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (q r t : polyGrading R 6 2)
    (q' r' t' : polyGrading S 6 2)
    (eq : MvPolynomial.map h q.val = q'.val) (er : MvPolynomial.map h r.val = r'.val) (et : MvPolynomial.map h t.val = t'.val) :
    ∃ g : (ambientTriple q' r' t').subscheme ⟶ (ambientTriple q r t).subscheme,
      IsPullback g (tripleProjection q' r' t') (tripleProjection q r t) (Spec.map (CommRingCat.ofHom h)) := by
  have ideals : (ambientTriple q r t).comap (projModelMap 6 h) = ambientTriple q' r' t' := by
    change (ringEquationIdeal q ⊔ ringEquationIdeal r ⊔ ringEquationIdeal t).comap _ = _
    rw [Scheme.IdealSheafData.comap_sup,Scheme.IdealSheafData.comap_sup,comap_ringEquationIdeal h q q' eq,comap_ringEquationIdeal h r r' er,comap_ringEquationIdeal h t t' et]
  obtain ⟨g,hs⟩ := GenusFour.Family.squareOfComap _ _ _ ideals
  exact ⟨g,hs.paste_vert (relativeAmbientSquare h)⟩


end
end FanoThreefolds.PanelE.GenusFive.Family

end

section

open scoped Polynomial Pointwise
open RingTheory.Sequence

namespace FanoThreefolds.PanelE.GenusFive
noncomputable section

private theorem weakPair_iff {A : Type*} [CommRing A] (r s : A) :
    IsWeaklyRegular A [r,s] ↔ IsSMulRegular A r ∧ ∀ x : A, r ∣ s*x → r ∣ x := by
  rw [isWeaklyRegular_cons_iff,isWeaklyRegular_singleton_iff,isSMulRegular_quotient_iff_mem_of_smul_mem]
  have span : r • (⊤ : Ideal A) = Ideal.span {r} := by
    simp [← Submodule.ideal_span_singleton_smul]
  simp only [span,Ideal.mem_span_singleton,smul_eq_mul]

/-- Dividing each of two successive nonzerodivisors by any ring factors
retains weak regularity, with no factoriality hypothesis on the ring. -/
theorem weakPair_of_multiples {A : Type*} [CommRing A] {r s b c : A}
    (rb : r ∣ b) (sc : s ∣ c) (h : IsWeaklyRegular A [b,c]) : IsWeaklyRegular A [r,s] := by
  obtain ⟨u,rfl⟩ := rb
  obtain ⟨v,rfl⟩ := sc
  obtain ⟨cancel,divide⟩ := (weakPair_iff _ _).mp h
  have regularR : IsSMulRegular A r := by
    intro x y h
    apply cancel
    change r*u*x=r*u*y
    change r*x=r*y at h
    linear_combination u*h
  have regularU : IsSMulRegular A u := by
    intro x y h
    apply cancel
    change r*u*x=r*u*y
    change u*x=u*y at h
    linear_combination r*h
  refine (weakPair_iff _ _).mpr ⟨regularR,?_⟩
  rintro x ⟨y,hy⟩
  have div : r*u ∣ (s*v)*(u*x) := ⟨v*y, by linear_combination (u*v)*hy⟩
  obtain ⟨z,hz⟩ := divide (u*x) div
  exact ⟨z,regularU (show u*x=u*(r*z) by linear_combination hz)⟩

private theorem free_of_unit_leading {A : Type*} [CommRing A] {Q : A[X]}
    (lead : IsUnit Q.leadingCoeff) : Module.Free A (AdjoinRoot Q) := by
  let Q' := lead.unit⁻¹ • Q
  have monic : Q'.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul lead
  have assoc : Associated Q' Q := by
    change Associated (lead.unit⁻¹ • Q) Q
    rw [Units.smul_def,← Polynomial.C_mul']
    exact associated_unit_mul_left _ _ ((lead.unit⁻¹).isUnit.map Polynomial.C)
  letI := monic.free_adjoinRoot
  exact Module.Free.of_equiv (AdjoinRoot.algEquivOfAssociated A Q' Q assoc).toLinearEquiv

/-- Elimination in one variable. In the quotient by the first polynomial,
each of the other two divides its scalar eliminant. Coprime eliminants
remain a weak regular pair after the free extension by the first root. -/
theorem weakTriple_of_eliminants {A : Type*} [CommRing A] [IsDomain A] [DecompositionMonoid A]
    (Q R S : A[X]) (lead : IsUnit Q.leadingCoeff) (b c : A) (bnz : b ≠ 0)
    (cop : IsRelPrime b c)
    (br : AdjoinRoot.mk Q R ∣ algebraMap A (AdjoinRoot Q) b)
    (cs : AdjoinRoot.mk Q S ∣ algebraMap A (AdjoinRoot Q) c) :
    IsWeaklyRegular A[X] [Q,R,S] := by
  let B := A[X] ⧸ Ideal.span {Q}
  letI : Module.Free A B := free_of_unit_leading lead
  have base : IsWeaklyRegular A [b,c] :=
    (weakPair_iff _ _).mpr ⟨fun _ _ e => mul_left_cancel₀ bnz e,
      fun x h => cop.dvd_of_dvd_mul_left h⟩
  have up : IsWeaklyRegular B [algebraMap A B b,algebraMap A B c] := base.of_flat (S := B)
  have tail : IsWeaklyRegular B [algebraMap A[X] B R,algebraMap A[X] B S] :=
    weakPair_of_multiples (A := B) (r := algebraMap A[X] B R) (s := algebraMap A[X] B S)
      (b := algebraMap A B b) (c := algebraMap A B c) br cs up
  have Qnz : Q ≠ 0 := fun eq => lead.ne_zero (by simp [eq])
  refine (isWeaklyRegular_cons_iff _ _ _).mpr ⟨fun _ _ e => mul_left_cancel₀ Qnz e,?_⟩
  let E : QuotSMulTop Q A[X] ≃ₗ[A[X]] B :=
    Submodule.quotEquivOfEq (Q • (⊤ : Ideal A[X])) (Ideal.span {Q})
      (by simp [← Submodule.ideal_span_singleton_smul])
  apply (E.isWeaklyRegular_congr [R,S]).mpr
  exact (isWeaklyRegular_map_algebraMap_iff (S := B) B [R,S]).mp tail

def elimLinear {A : Type*} [CommRing A] (Q R : A[X]) (i : ℕ) : A :=
  Q.coeff 2 * R.coeff i - R.coeff 2 * Q.coeff i

/-- Constant norm of the linear remainder after eliminating the square term. -/
def quarticEliminant {A : Type*} [CommRing A] (Q R : A[X]) : A :=
  Q.coeff 2 * elimLinear Q R 0 ^ 2 - Q.coeff 1 * elimLinear Q R 1 * elimLinear Q R 0 +
    Q.coeff 0 * elimLinear Q R 1 ^ 2

private theorem quadratic_repr {A : Type*} [CommRing A] (P : A[X]) (h : P.natDegree ≤ 2) :
    P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1)*Polynomial.X +
      Polynomial.C (P.coeff 2)*Polynomial.X^2 := by
  simpa [Finset.sum_range_succ] using
    P.as_sum_range_C_mul_X_pow' (n := 3) (by omega)

theorem mk_dvd_quarticEliminant {A : Type*} [CommRing A] (Q R : A[X])
    (hq : Q.natDegree ≤ 2) (hr : R.natDegree ≤ 2) :
    AdjoinRoot.mk Q R ∣ algebraMap A (AdjoinRoot Q) (quarticEliminant Q R) := by
  let z := AdjoinRoot.root Q
  let f : A →+* AdjoinRoot Q := algebraMap A (AdjoinRoot Q)
  let e := f (elimLinear Q R 1)
  let d := f (elimLinear Q R 0)
  have eqQ : f (Q.coeff 0)+f (Q.coeff 1)*z+f (Q.coeff 2)*z^2=0 := by
    have h := congrArg (AdjoinRoot.mk Q) (quadratic_repr Q hq)
    simpa only [AdjoinRoot.mk_self,map_add,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      f,AdjoinRoot.algebraMap_eq,z] using h.symm
  have eqR : AdjoinRoot.mk Q R = f (R.coeff 0)+f (R.coeff 1)*z+f (R.coeff 2)*z^2 := by
    simpa only [map_add,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      f,AdjoinRoot.algebraMap_eq,z] using congrArg (AdjoinRoot.mk Q) (quadratic_repr R hr)
  have line : f (Q.coeff 2)*AdjoinRoot.mk Q R=e*z+d := by
    rw [eqR]
    dsimp only [e,d,elimLinear]
    simp only [map_sub,map_mul]
    linear_combination f (R.coeff 2)*eqQ
  refine ⟨-(f (Q.coeff 2))*(f (Q.coeff 2)*e*z+f (Q.coeff 1)*e-f (Q.coeff 2)*d),?_⟩
  change f (quarticEliminant Q R) = _
  simp only [quarticEliminant,map_add,map_sub,map_mul,map_pow]
  change f (Q.coeff 2)*d^2-f (Q.coeff 1)*e*d+f (Q.coeff 0)*e^2=_
  linear_combination e^2*eqQ + (f (Q.coeff 2)*e*z+f (Q.coeff 1)*e-f (Q.coeff 2)*d)*line

end
end FanoThreefolds.PanelE.GenusFive

end

section

open MvPolynomial RingTheory.Sequence
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.GenusFive
universe u
noncomputable section

def eliminant {A : Type u} [CommRing A] (q r : MvPolynomial (Fin 7) A) :
    MvPolynomial (Fin 6) A := quarticEliminant (finSuccEquiv A 6 q) (finSuccEquiv A 6 r)

def regularCoefficient {A : Type u} [CommRing A] (q r s : MvPolynomial (Fin 7) A) : A :=
  let f := GenusFour.linePolynomial (eliminant q r)
  let g := GenusFour.linePolynomial (eliminant q s)
  ((finSuccEquiv A 6 q).coeff 2).coeff 0 * (f.coeff 4 * f.resultant g 4 4)

private theorem degree_le {K : Type u} [Field K] {n d : ℕ} (q : polyGrading K n d) :
    q.val.totalDegree ≤ d := by
  by_cases z : q.val = 0
  · simp [z]
  · exact (q.property.totalDegree z).le

private theorem layerDegree {K : Type u} [Field K] (q : polyGrading K 6 2)
    (i : ℕ) : ((finSuccEquiv K 6 q.val).coeff i).totalDegree ≤ 2-i := by
  by_cases z : (finSuccEquiv K 6 q.val).coeff i = 0
  · simp [z]
  · have h := totalDegree_coeff_finSuccEquiv_add_le q.val i z
    have := degree_le q
    omega

private theorem eliminantDegree {K : Type u} [Field K] (q r : polyGrading K 6 2) :
    (eliminant q.val r.val).totalDegree ≤ 4 := by
  let P := finSuccEquiv K 6 q.val
  let R := finSuccEquiv K 6 r.val
  have a : (P.coeff 2).totalDegree ≤ 0 := layerDegree q 2
  have b : (P.coeff 1).totalDegree ≤ 1 := layerDegree q 1
  have c : (P.coeff 0).totalDegree ≤ 2 := layerDegree q 0
  have a' : (R.coeff 2).totalDegree ≤ 0 := layerDegree r 2
  have remDegree (i : ℕ) : (elimLinear P R i).totalDegree ≤ 2-i := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simpa only [Nat.zero_add] using Nat.add_le_add a (layerDegree r i))
    · exact (totalDegree_mul _ _).trans (by simpa only [Nat.zero_add] using Nat.add_le_add a' (layerDegree q i))
  let v := elimLinear P R 1
  let w := elimLinear P R 0
  have dv : v.totalDegree ≤ 1 := remDegree 1
  have dw : w.totalDegree ≤ 2 := remDegree 0
  change (P.coeff 2*w^2-P.coeff 1*v*w+P.coeff 0*v^2).totalDegree ≤ 4
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add a ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 dw)))
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans (Nat.add_le_add b dv)) dw)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add c ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 dv)))

/-- The specialized univariate resultant detects all common factors of the
quartic eliminants, using that the first one has scalar leading coefficient. -/
private theorem quartics_relPrime {K : Type u} [Field K] (b c : MvPolynomial (Fin 6) K)
    (hb : b.totalDegree ≤ 4) (hc : c.totalDegree ≤ 4)
    (hl : (GenusFour.linePolynomial b).coeff 4 ≠ 0)
    (hr : (GenusFour.linePolynomial b).resultant (GenusFour.linePolynomial c) 4 4 ≠ 0) :
    b ≠ 0 ∧ IsRelPrime b c := by
  let e := finSuccEquiv K 5
  let ψ := MvPolynomial.eval (Pi.single (0 : Fin 5) (1 : K))
  let P := e b
  let T := e c
  have db : P.natDegree ≤ 4 := (natDegree_finSuccEquiv b).le.trans ((degreeOf_le_totalDegree _ _).trans hb)
  have dc : T.natDegree ≤ 4 := (natDegree_finSuccEquiv c).le.trans ((degreeOf_le_totalDegree _ _).trans hc)
  have nz : P.coeff 4 ≠ 0 := fun z => hl (show (P.map ψ).coeff 4 = 0 by rw [Polynomial.coeff_map,z,map_zero])
  have pdeg : P.natDegree = 4 := le_antisymm db (Polynomial.le_natDegree_of_ne_zero nz)
  have d := totalDegree_coeff_finSuccEquiv_add_le b 4 nz
  change (P.coeff 4).totalDegree + 4 ≤ b.totalDegree at d
  have scalar := totalDegree_eq_zero_iff_eq_C.mp (show (P.coeff 4).totalDegree = 0 by omega)
  have unit : IsUnit P.leadingCoeff := by
    rw [← Polynomial.coeff_natDegree,pdeg,scalar]
    exact (isUnit_iff_ne_zero.mpr (fun z => nz (scalar.trans (by simp [z])))).map MvPolynomial.C
  have res : P.resultant T 4 4 ≠ 0 := fun z => hr (show (P.map ψ).resultant (T.map ψ) 4 4 = 0 by
    rw [Polynomial.resultant_map_map,z,map_zero])
  obtain ⟨l,m,_,_,bez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P T db dc (Or.inl (by decide))
  refine ⟨fun z => nz (by simp [P,e,z]),?_⟩
  intro v hv hw
  have vp := map_dvd e hv
  have vc : e v ∣ Polynomial.C (P.resultant T 4 4) := by
    rw [← bez]
    exact dvd_add (dvd_mul_of_dvd_left vp _) (dvd_mul_of_dvd_left (map_dvd e hw) _)
  have deg : (e v).natDegree ≤ 0 := by
    simpa using Polynomial.natDegree_le_of_dvd vc (Polynomial.C_ne_zero.mpr res)
  have ev := Polynomial.eq_C_of_natDegree_le_zero deg
  have u := isUnit_of_dvd_unit (Polynomial.leadingCoeff_dvd_leadingCoeff vp) unit
  rw [ev,Polynomial.leadingCoeff_C] at u
  have vu : IsUnit (e v) := by rw [ev]; exact u.map Polynomial.C
  simpa using vu.map e.symm.toRingHom

theorem regularTriple_of_regularCoefficient_ne_zero {K : Type u} [Field K]
    (q r s : polyGrading K 6 2) (h : regularCoefficient q.val r.val s.val ≠ 0) :
    RegularTriple q r s := by
  let A := MvPolynomial (Fin 6) K
  let e := finSuccEquiv K 6
  let P := e q.val
  let R := e r.val
  let S := e s.val
  let b := eliminant q.val r.val
  let c := eliminant q.val s.val
  have nz := mul_ne_zero_iff.mp h
  have nz' := mul_ne_zero_iff.mp nz.2
  obtain ⟨bnz,cop⟩ := quartics_relPrime b c (eliminantDegree q r) (eliminantDegree q s) nz'.1 nz'.2
  have bound (f : polyGrading K 6 2) : (e f.val).natDegree ≤ 2 :=
    (natDegree_finSuccEquiv f.val).le.trans ((degreeOf_le_totalDegree _ _).trans (degree_le f))
  have nonzero : P.coeff 2 ≠ 0 := fun z => nz.1 (by change (P.coeff 2).coeff 0 = 0; simp [z])
  have lc : IsUnit P.leadingCoeff := by
    rw [← Polynomial.coeff_natDegree,le_antisymm (bound q) (Polynomial.le_natDegree_of_ne_zero nonzero)]
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (layerDegree q 2))
    rw [eq]
    exact (isUnit_iff_ne_zero.mpr nz.1).map MvPolynomial.C
  have weak := weakTriple_of_eliminants P R S lc b c bnz cop
    (mk_dvd_quarticEliminant P R (bound q) (bound r))
    (mk_dvd_quarticEliminant P S (bound q) (bound s))
  have orig : IsWeaklyRegular (MvPolynomial (Fin 7) K) [q.val,r.val,s.val] := by
    apply (e.toRingEquiv.toAddEquiv.isWeaklyRegular_congr
      (as := [q.val,r.val,s.val]) (bs := [P,R,S]) ?_).mpr weak
    exact .cons (fun x => map_mul e _ _) (.cons (fun x => map_mul e _ _) (.cons (fun x => map_mul e _ _) .nil))
  refine ⟨orig,?_⟩
  let v : MvPolynomial (Fin 7) K →+* K := MvPolynomial.constantCoeff
  have mem (f : polyGrading K 6 2) : f.val ∈ RingHom.ker v := by
    change f.val.coeff 0 = 0
    exact f.property.coeff_eq_zero (by simp)
  have le : Ideal.ofList [q.val,r.val,s.val] ≤ RingHom.ker v := by
    simp only [Ideal.ofList_cons,Ideal.ofList_nil,sup_bot_eq,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    exact ⟨mem q,mem r,mem s⟩
  rw [Ideal.smul_eq_mul,Ideal.mul_top]
  exact fun eq => RingHom.ker_ne_top v (top_unique (eq.le.trans le))

theorem finSucc_map_coeffs {A B : Type u} [CommRing A] [CommRing B] (h : A →+* B)
    (p : MvPolynomial (Fin 7) A) :
    finSuccEquiv B 6 (MvPolynomial.map h p) = (finSuccEquiv A 6 p).map (MvPolynomial.map h) := by
  have eq : (finSuccEquiv B 6).toRingHom.comp (MvPolynomial.map h) =
      (Polynomial.mapRingHom (MvPolynomial.map h)).comp (finSuccEquiv A 6).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun eq p

theorem eliminant_map {A B : Type u} [CommRing A] [CommRing B] (h : A →+* B)
    (q r : MvPolynomial (Fin 7) A) :
    eliminant (MvPolynomial.map h q) (MvPolynomial.map h r) = MvPolynomial.map h (eliminant q r) := by
  simp only [eliminant,finSucc_map_coeffs,quarticEliminant,elimLinear,Polynomial.coeff_map,
    map_add,map_mul,map_pow,map_sub]

theorem regularCoefficient_map {A B : Type u} [CommRing A] [CommRing B] (h : A →+* B)
    (q r s : MvPolynomial (Fin 7) A) : regularCoefficient (MvPolynomial.map h q)
      (MvPolynomial.map h r) (MvPolynomial.map h s) = h (regularCoefficient q r s) := by
  have line (b : MvPolynomial (Fin 7) A) : GenusFour.linePolynomial
      (eliminant (MvPolynomial.map h q) (MvPolynomial.map h b)) =
      (GenusFour.linePolynomial (eliminant q b)).map h :=
    (congrArg GenusFour.linePolynomial (eliminant_map h q b)).trans
      (GenusFour.linePolynomial_map h _)
  have result := (congrArg₂ (fun f g : Polynomial B => f.resultant g 4 4) (line r) (line s)).trans
    (Polynomial.resultant_map_map (GenusFour.linePolynomial (eliminant q r))
      (GenusFour.linePolynomial (eliminant q s)) 4 4 h)
  unfold regularCoefficient
  dsimp only
  rw [map_mul h,map_mul h]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ result)
  · simp only [finSucc_map_coeffs,Polynomial.coeff_map,MvPolynomial.coeff_map]
  · rw [line r,Polynomial.coeff_map]

end
end FanoThreefolds.PanelE.GenusFive

end

section

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.GenusFive.Family

/-- The chart coordinate ring of the simultaneous zero scheme uses the three
dehomogenizations of the supplied equations, also at a singular point. -/
theorem triple_chartKernel {k : Type u} [CommRing k] (F G H : polyGrading k 6 2) (j : Fin 7) :
    let D := ringEquationIdeal F ⊔ ringEquationIdeal G ⊔ ringEquationIdeal H
    RingHom.ker (chartPresentation D.subschemeι j) =
      Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G, dehomCoeff k j H]) := by
  intro D
  let U : (AlgebraicGeometry.Proj (polyGrading k 6)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 6) (X j), isAffineOpen_basicOpen_X (R := k) j⟩
  let e := sectionsChartEquiv k j
  let J := Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G, dehomCoeff k j H])
  have eqn {d : ℕ} (T : polyGrading k 6 d) : (ringEquationIdeal T).ideal U = Ideal.span {e (dehomCoeff k j T)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (ringEquationIdeal T), Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k T _ (Scheme.IdealSheafData.ker_subschemeι _) j
  have pair : Set.range ![dehomCoeff k j F, dehomCoeff k j G, dehomCoeff k j H] =
      {dehomCoeff k j F, dehomCoeff k j G, dehomCoeff k j H} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp
    · rintro (rfl | rfl | hx)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2, (Set.mem_singleton_iff.mp hx).symm⟩
  have ker : RingHom.ker (D.subschemeι.app U.1).hom = J.map e.toRingHom := by
    dsimp only [J]
    rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Ideal.map_span, pair,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, Ideal.span_insert, Ideal.span_insert, ← sup_assoc]
    exact congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (eqn F) (eqn G)) (eqn H)
  change (RingHom.ker (D.subschemeι.app U.1).hom).comap e.toRingHom = J
  rw [ker]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)

/-- Smoothness of these seven explicit chart quotients gives smoothness of the
original scheme with its projection to the coefficient field. -/
theorem triple_smooth_of_chart_quotients {k : Type u} [CommRing k] (F G H : polyGrading k 6 2)
    (smooth : ∀ j : Fin 7, Algebra.Smooth k
      (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G, dehomCoeff k j H]))) :
    let D := ringEquationIdeal F ⊔ ringEquationIdeal G ⊔ ringEquationIdeal H
    Smooth (D.subschemeι ≫ projToSpecCoeff k 6) := by
  intro D
  let i := D.subschemeι
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (Q := RingHom.Smooth)
    (fun j : Fin 7 => ⟨subschemeChart i j, isAffineOpen_subschemeChart i j⟩)
    (iSup_subschemeChart_eq_top i) fun j => ?_
  let ψ := ((i ≫ projToSpecCoeff k 6).appLE ⊤ (subschemeChart i j) le_top).hom
  let e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have comp : ψ.comp e.toRingHom = (chartPresentation i j).comp C := by
    ext r
    exact (chartPresentation_C i j r).symm
  let J := Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G, dehomCoeff k j H])
  have h : RingHom.Smooth ((chartPresentation i j).comp C) := by
    letI : Algebra k Γ(D.subscheme, subschemeChart i j) := ((chartPresentation i j).comp C).toAlgebra
    let eq : (MvPolynomial (Fin 6) k ⧸ J) ≃ₐ[k] Γ(D.subscheme, subschemeChart i j) :=
      { (Ideal.quotEquivOfEq (triple_chartKernel F G H j).symm).trans
        (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective i j)) with
        commutes' := fun _ => rfl }
    letI := smooth j
    exact Algebra.Smooth.of_equiv eq
  have finish := RingHom.Smooth.respectsIso.2 (ψ.comp e.toRingHom) e.symm (comp ▸ h)
  rwa [RingHom.comp_assoc, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
    RingHom.ext e.apply_symm_apply, RingHom.comp_id] at finish

end FanoThreefolds.PanelE.GenusFive.Family

end

end

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open scoped BigOperators

universe u
namespace FanoThreefolds.PanelE.GenusFive
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def exampleForm (k : Type u) [Field k] (s : Fin 3) : polyGrading k 6 2 :=
  ⟨∑ i : Fin 7, C ((i.val : k)^s.val) * X i ^ 2,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _⟩

theorem exampleEquations (k : Type u) [Field k] (s : Fin 3) :
    (Family.equationAt (exampleForm k 0) (exampleForm k 1) (exampleForm k 2) s).val =
      ∑ i : Fin 7, C ((i.val : k)^s.val) * X i ^ 2 := by fin_cases s <;> rfl

private theorem exampleDerivative (k : Type u) [Field k] (s : Fin 3) (i : Fin 7) :
    pderiv i (exampleForm k s).val = C ((i.val : k)^s.val) * (2 * X i) := by
  classical
  change pderiv i (∑ b : Fin 7, C ((b.val : k)^s.val) * X b ^ 2) = _
  rw [map_sum,Finset.sum_eq_single i]
  · simp [pderiv_C_mul,pderiv_pow,pderiv_X]
  · intro b _ hb
    simp [pderiv_C_mul,pderiv_pow,pderiv_X,hb,Ne.symm hb]
  · simp

private theorem example_chart_minor {k K : Type u} [Field k] [CommRing K] [IsDomain K]
    [CharZero K] (j : Fin 7) (φ : MvPolynomial (Fin 6) k →+* K)
    (zero : ∀ s : Fin 3, φ (dehomCoeff k j (exampleForm k s)) = 0) :
    ∃ e : Fin 3 ↪ Fin 6, φ (Matrix.of (fun p s : Fin 3 =>
      pderiv (e p) (dehomCoeff k j (exampleForm k s)))).det ≠ 0 := by
  classical
  let σ : MvPolynomial (Fin 7) k →+* K := φ.comp (dehomCoeff k j)
  let ψ : k →+* K := σ.comp C
  let x (i : Fin 7) := σ (X i)
  let a (i : Fin 7) := (i.val : K)
  have sum (s : Fin 3) : ∑ i : Fin 7, (a i)^s.val * (x i)^2 = 0 := by
    calc _ = ∑ i : Fin 7, ψ ((i.val : k)^s.val) * (x i)^2 := by simp [a]
         _ = σ (exampleForm k s).val := by
           change _ = σ (∑ i : Fin 7, C ((i.val : k)^s.val) * X i^2)
           simp only [map_sum,map_mul,map_pow] <;> rfl
         _ = 0 := zero s
  have hj : x j ≠ 0 := by
    change φ (dehomCoeff k j (X j)) ≠ 0
    rw [dehomCoeff_X_self,map_one]
    exact one_ne_zero
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,hn⟩ := threeQuadrics_minor_coordinates a x
    (fun l m h => Fin.ext (Nat.cast_injective h))
    (by simpa using sum 0) (by simpa using sum 1) (by simpa using sum 2) j hj
  obtain ⟨p', rfl⟩ := (Fin.eq_self_or_eq_succAbove j p).resolve_left hp
  obtain ⟨q', rfl⟩ := (Fin.eq_self_or_eq_succAbove j q).resolve_left hq
  obtain ⟨r', rfl⟩ := (Fin.eq_self_or_eq_succAbove j r).resolve_left hr
  have h₁ : p' ≠ q' := fun h => hpq (congrArg j.succAbove h)
  have h₂ : p' ≠ r' := fun h => hpr (congrArg j.succAbove h)
  have h₃ : q' ≠ r' := fun h => hqr (congrArg j.succAbove h)
  let e : Fin 3 ↪ Fin 6 := ⟨![p',q',r'], by
    intro l m h
    fin_cases l <;> fin_cases m
    all_goals
      first
      | rfl
      | exact (h₁ h).elim
      | exact (h₁ h.symm).elim
      | exact (h₂ h).elim
      | exact (h₂ h.symm).elim
      | exact (h₃ h).elim
      | exact (h₃ h.symm).elim⟩
  have der (l : Fin 6) (s : Fin 3) :
      φ (pderiv l (dehomCoeff k j (exampleForm k s))) =
        (a (j.succAbove l))^s.val * (2 * x (j.succAbove l)) := by
    rw [pderiv_dehomCoeff,exampleDerivative]
    change σ (C _ * (2 * X _)) = _
    have c (z : k) : σ (C z) = ψ z := rfl
    simp only [map_mul,c,map_pow,map_natCast,map_ofNat,a,x]
  refine ⟨e, fun h => ?_⟩
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.of_apply,map_add,map_sub,map_mul,der] at h
  simp only [show e 0 = p' from rfl, show e 1 = q' from rfl, show e 2 = r' from rfl,
    show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
    show (2 : Fin 3).val = 2 from rfl] at h
  apply mul_ne_zero (by norm_num : (8 : K) ≠ 0) hn
  linear_combination h

private theorem example_chart_smooth (k : Type u) [Field k] [CharZero k] (j : Fin 7) :
    let δ := dehomCoeff k j
    Algebra.Smooth k (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range
      ![δ (exampleForm k 0),δ (exampleForm k 1),δ (exampleForm k 2)])) := by
  classical
  intro δ
  let v : Fin 3 → MvPolynomial (Fin 6) k := fun s => δ (exampleForm k s)
  have eq : ![δ (exampleForm k 0),δ (exampleForm k 1),δ (exampleForm k 2)] = v := by
    funext i; fin_cases i <;> rfl
  rw [eq]
  apply smooth_quotient_of_jacobian_minors v
  intro q
  let I := Ideal.span (Set.range v)
  let K := (MvPolynomial (Fin 6) k ⧸ I) ⧸ q.asIdeal
  let φ : MvPolynomial (Fin 6) k →+* K := (Ideal.Quotient.mk q.asIdeal).comp (Ideal.Quotient.mk I)
  letI : CharZero K := charZero_of_injective_ringHom (φ.comp C).injective
  have hv (l : Fin 3) : φ (v l) = 0 := by
    change Ideal.Quotient.mk q.asIdeal (Ideal.Quotient.mk I (v l)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l)),map_zero]
  have projectiveZero (s : Fin 3) : φ (dehomCoeff k j (exampleForm k s)) = 0 := hv s
  obtain ⟨e,he⟩ := example_chart_minor (k := k) (K := K) j φ projectiveZero
  exact ⟨e,fun h => he (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩

theorem example_smooth (k : Type u) [Field k] [CharZero k] :
    Smooth ((tripleIdeal (exampleForm k 0) (exampleForm k 1) (exampleForm k 2)).subschemeι ≫
      projToSpecCoeff k 6) :=
  Family.triple_smooth_of_chart_quotients _ _ _ (example_chart_smooth k)

end FanoThreefolds.PanelE.GenusFive

end

section

open MvPolynomial
open scoped BigOperators Polynomial

namespace FanoThreefolds.PanelE.GenusFive
universe u
noncomputable section

private def tailForm (k : Type u) [Field k] (s : Fin 3) : MvPolynomial (Fin 6) k :=
  ∑ i : Fin 6, C ((i.succ.val : k)^s.val)*X i^2

private theorem example_split (k : Type u) [Field k] (s : Fin 3) :
    finSuccEquiv k 6 (exampleForm k s).val =
      Polynomial.C (C ((0 : k)^s.val)) * Polynomial.X^2 + Polynomial.C (tailForm k s) := by
  change finSuccEquiv k 6 (∑ i : Fin 7, C ((i.val : k)^s.val)*X i^2) = _
  rw [Fin.sum_univ_succ]
  simp only [map_sum,map_add,map_mul,map_pow,finSuccEquiv_X_zero,finSuccEquiv_X_succ,Fin.val_zero,
    Nat.cast_zero,tailForm]
  have c (a : k) : finSuccEquiv k 6 (C a) = Polynomial.C (C a) := by simp [finSuccEquiv_apply]
  simp only [c,map_sum,map_mul,map_pow]

private theorem example_slices (k : Type u) [Field k] :
    ((finSuccEquiv k 6 (exampleForm k 0).val).coeff 2 = 1) ∧
      (∀ j : Fin 3, j ≠ 0 → eliminant (exampleForm k 0).val (exampleForm k j).val =
        (tailForm k j)^2) := by
  constructor
  · rw [example_split]
    simp [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C]
  · intro j hj
    have nonzero : j.val ≠ 0 := fun eq => hj (Fin.ext eq)
    simp [eliminant,quarticEliminant,elimLinear,example_split,nonzero,
      Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C,Polynomial.coeff_X_pow]

private def lineMap (k : Type u) [Field k] : MvPolynomial (Fin 6) k →+* k[X] :=
  (Polynomial.mapRingHom (eval (Pi.single (0 : Fin 5) (1 : k)))).comp (finSuccEquiv k 5).toRingHom

private theorem lineCoordinate (k : Type u) [Field k] (i : Fin 6) :
    lineMap k (X i) = if i = 0 then Polynomial.X else if i = 1 then 1 else 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lineMap,finSuccEquiv_X_zero]
  · change ((finSuccEquiv k 5) (X j.succ)).map (eval (Pi.single 0 (1:k))) = _
    rw [finSuccEquiv_X_succ,Polynomial.map_C,eval_X]
    fin_cases j <;> simp [Pi.single_apply]

private theorem tailLine (k : Type u) [Field k] (s : Fin 3) :
    lineMap k (tailForm k s) = Polynomial.X^2 + Polynomial.C ((2 : k)^s.val) := by
  have c (z : k) : lineMap k (C z) = Polynomial.C z := by simp [lineMap,finSuccEquiv_apply]
  change lineMap k (∑ i : Fin 6, C ((i.succ.val : k)^s.val)*X i^2) = _
  simp only [map_sum,map_mul,map_pow,c,lineCoordinate]
  simp [Fin.sum_univ_succ] <;> rw [map_ofNat (Polynomial.C : k →+* k[X]) 2] <;> norm_num

theorem example_regularCoefficient_ne_zero (k : Type u) [Field k] [CharZero k] :
    regularCoefficient (exampleForm k 0).val (exampleForm k 1).val (exampleForm k 2).val ≠ 0 := by
  let f := Polynomial.X^2 + Polynomial.C (2:k)
  let g := Polynomial.X^2 + Polynomial.C (4:k)
  have hl (s : Fin 3) (hs : s ≠ 0) : GenusFour.linePolynomial
      (eliminant (exampleForm k 0).val (exampleForm k s).val) =
      (Polynomial.X^2+Polynomial.C ((2:k)^s.val))^2 := by
    change lineMap k _ = _
    rw [(example_slices k).2 s hs,map_pow,tailLine]
  have l₁ : GenusFour.linePolynomial (eliminant (exampleForm k 0).val (exampleForm k 1).val) = f^2 := by
    simpa [f] using hl 1 (by decide)
  have l₂ : GenusFour.linePolynomial (eliminant (exampleForm k 0).val (exampleForm k 2).val) = g^2 := by
    convert hl 2 (by decide) using 1 <;> norm_num [g]
  have fc : IsCoprime f g := by
    refine ⟨Polynomial.C (-(2:k)⁻¹),Polynomial.C ((2:k)⁻¹),?_⟩
    have h : ((2:k)⁻¹)*2=1 := inv_mul_cancel₀ (by norm_num)
    have hz := congrArg (Polynomial.C : k →+* k[X]) h
    simp only [map_mul,map_one,map_ofNat] at hz
    simp only [f,g,map_neg,map_ofNat]
    linear_combination hz
  have df : (f^2).natDegree=4 := by simp [f,Polynomial.natDegree_pow,Polynomial.natDegree_X_pow_add_C]
  have dg : (g^2).natDegree=4 := by simp [g,Polynomial.natDegree_pow,Polynomial.natDegree_X_pow_add_C]
  have monic : f.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have lead : (f^2).coeff 4 = 1 := by rw [← df,Polynomial.coeff_natDegree]; exact (monic.pow 2).leadingCoeff
  have nr : Polynomial.resultant (f^2) (g^2) (f^2).natDegree (g^2).natDegree ≠ 0 := by
    intro z
    exact (Polynomial.resultant_eq_zero_iff.mp z).2 fc.pow
  rw [df,dg] at nr
  have comparison := congrArg₂ (fun p q : k[X] => p.resultant q 4 4) l₁ l₂
  have coeffComparison := (congrArg (fun p : k[X] => p.coeff 4) l₁).trans lead
  have first : ((finSuccEquiv k 6 (exampleForm k 0).val).coeff 2).coeff 0 ≠ 0 := by
    rw [(example_slices k).1]; simp
  exact mul_ne_zero first (mul_ne_zero (fun z => one_ne_zero (coeffComparison.symm.trans z))
    (fun z => nr (comparison.symm.trans z)))

end
end FanoThreefolds.PanelE.GenusFive

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap)
open FanoThreefolds.PanelG.RegularCut

namespace FanoThreefolds.PanelE.GenusFive.Family
universe u
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible cutBaseInvertible cutTwistInvertible
noncomputable section

private theorem effectiveAfterPrefix {K : Type u} [Field K] (ls : List (Form K 6)) (f : Form K 6)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) K) ((ls ++ [f]).map fun b => b.2.val))
    (J : (AlgebraicGeometry.Proj (polyGrading K 6)).IdealSheafData) (hJ : formsIdeal ls=J) :
    Stacks.Divisors.IsEffectiveCartierDivisor ((ringEquationIdeal f.2).comap J.subschemeι) := by
  subst J
  let i := (formsIdeal ls).subschemeι
  have regZ := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection (formsIdeal ls).subscheme _
    (cutSection i f)).2 (regular_cutSection_of_regular_append ls f reg)
  exact (congrArg Stacks.Divisors.IsEffectiveCartierDivisor (cutIdeal_eq_comap i f)).mp regZ

private theorem firstQuadricCartier {K : Type u} [Field K] (q : polyGrading K 6 2) (nq : q.val ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (ringEquationIdeal q) := by
  let P := AlgebraicGeometry.Proj (polyGrading K 6)
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj K 6
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading K 6) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading K 6) (2 : ℤ)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := P)
    (twistingSheaf (polyGrading K 6) (2 : ℤ)) (degreeSection (polyGrading K 6) 2 q)
    (Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero K 6 2 q nq)

private theorem regularFieldCuts {K : Type u} [Field K] (q r s : polyGrading K 6 2)
    (reg : RegularTriple q r s) :
    Stacks.Divisors.IsEffectiveCartierDivisor (ringEquationIdeal q) ∧
      Stacks.Divisors.IsEffectiveCartierDivisor ((ringEquationIdeal r).comap (ringEquationIdeal q).subschemeι) ∧
      Stacks.Divisors.IsEffectiveCartierDivisor ((ringEquationIdeal s).comap
        (ringEquationIdeal q ⊔ ringEquationIdeal r).subschemeι) := by
  let a : Form K 6 := ⟨2,q⟩
  let b : Form K 6 := ⟨2,r⟩
  let c : Form K 6 := ⟨2,s⟩
  have ha : formsIdeal [a] = ringEquationIdeal q := by
    change formsIdeal [a] = equationIdeal a.2
    simpa only [List.nil_append,formsIdeal_nil,bot_sup_eq] using formsIdeal_snoc [] a
  have hb : formsIdeal [a,b] = ringEquationIdeal q ⊔ ringEquationIdeal r := by
    change formsIdeal ([a] ++ [b]) = _
    rw [formsIdeal_snoc,ha]; rfl
  have first := ((RingTheory.Sequence.isRegular_cons_iff (MvPolynomial (Fin 7) K)
    q.val [r.val,s.val]).mp reg).1
  have nq : q.val ≠ 0 := fun h => one_ne_zero (first (show q.val • (1 : MvPolynomial (Fin 7) K) =
    q.val • (0 : MvPolynomial (Fin 7) K) by rw [h];simp))
  refine ⟨firstQuadricCartier q nq,?_,?_⟩
  · have ab : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 7) K) [q.val,r.val] :=
      regularPrefix [q.val,r.val] [s.val] reg
    exact effectiveAfterPrefix [a] b ab _ ha
  · exact effectiveAfterPrefix [a,b] c reg _ hb

private theorem cartierTransfer {X Y Z : Scheme.{u}} (I : Z.IdealSheafData)
    (e : X ≅ Y) (f : Y ⟶ Z) (g : X ⟶ Z) (tri : e.hom ≫ f=g) (J : Y.IdealSheafData)
    (hj : I.comap f=J) (hc : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g) := by
  rw [← tri,I.comap_comp e.hom f,hj]
  exact Stacks.Divisors.isPullbackDefined_of_flat e.hom J hc

private theorem equationPrincipal {R : Type u} [CommRing R] (q : polyGrading R 6 2) :
    Stacks.Divisors.IsLocallyPrincipal (ringEquationIdeal q) := by
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading R 6) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 6) (2 : ℤ)
  exact AlgebraicGeometry.isLocallyPrincipal_zeroScheme _ _ _

private theorem relativeNext {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : (AlgebraicGeometry.Proj (polyGrading R 6)).IdealSheafData) (q : polyGrading R 6 2)
    [Flat (I.subschemeι ≫ projToSpecCoeff R 6)] [LocallyOfFinitePresentation (I.subschemeι ≫ projToSpecCoeff R 6)]
    (fib : ∀ (K : Type u) [Field K] (h : R →+* K), Stacks.Divisors.IsEffectiveCartierDivisor
      ((ringEquationIdeal (mapEquation h q)).comap (I.comap (projModelMap 6 h)).subschemeι)) :
    Stacks.Divisors.IsRelativeEffectiveCartierDivisor (I.subschemeι ≫ projToSpecCoeff R 6)
      ((ringEquationIdeal q).comap I.subschemeι) := by
  let f := I.subschemeι ≫ projToSpecCoeff R 6
  let D := (ringEquationIdeal q).comap I.subschemeι
  refine Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres f D
    (Stacks.Divisors.isLocallyPrincipal_comap I.subschemeι _ (equationPrincipal q)) ?_
  intro a
  let K := (Spec (.of R)).residueField a
  let h : R →+* K := (Spec.preimage ((Spec (.of R)).fromSpecResidueField a)).hom
  let J := I.comap (projModelMap 6 h)
  have ambient : IsPullback (projModelMap 6 h) (projToSpecCoeff K 6) (projToSpecCoeff R 6)
      ((Spec (.of R)).fromSpecResidueField a) := by
    have e : Spec.map (CommRingCat.ofHom h) = (Spec (.of R)).fromSpecResidueField a := Spec.map_preimage _
    exact e ▸ relativeAmbientSquare h
  obtain ⟨w,sq⟩ := GenusFour.Family.squareOfComap (projModelMap 6 h) I J rfl
  have outer := sq.paste_vert ambient
  have comp : D.comap w = (ringEquationIdeal (mapEquation h q)).comap J.subschemeι := by
    change ((ringEquationIdeal q).comap I.subschemeι).comap w = _
    rw [← Scheme.IdealSheafData.comap_comp,sq.w,Scheme.IdealSheafData.comap_comp,
      comap_ringEquationIdeal h q (mapEquation h q) rfl]
  exact cartierTransfer D outer.isoPullback.symm w (f.fiberι a) outer.isoPullback_inv_fst _
    comp (fib K h)

private theorem dimensionTransport {X Y : Scheme.{u}} {f g : X ⟶ Y}
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] {n : ℕ} (e : f=g)
    (flat : Flat f) (dim : RelativeDimension f n) : Flat g ∧ RelativeDimension g n := by
  cases e
  exact ⟨flat,dim⟩

private theorem relative_step {X Y : Scheme.{u}} (p : X ⟶ Y) [LocallyOfFiniteType p]
    (I J : X.IdealSheafData) (n : ℕ) (dim : RelativeDimension (I.subschemeι ≫ p) (n+1))
    (rel : Stacks.Divisors.IsRelativeEffectiveCartierDivisor (I.subschemeι ≫ p) (J.comap I.subschemeι)) :
    Flat ((I ⊔ J).subschemeι ≫ p) ∧ RelativeDimension ((I ⊔ J).subschemeι ≫ p) n := by
  let D := J.comap I.subschemeι
  let i := D.subschemeι ≫ I.subschemeι
  have next := relativeDimension_of_isRelativeEffectiveCartierDivisor (I.subschemeι ≫ p) n dim D rel
  letI : Flat (D.subschemeι ≫ I.subschemeι ≫ p) := rel.2
  have ker : i.ker = I ⊔ J := by
    change ((J.comap I.subschemeι).subschemeι ≫ I.subschemeι).ker = _
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,Stacks.IdealSheaf.map_comap_of_isClosedImmersion,
      Scheme.IdealSheafData.ker_subschemeι,sup_comm]
  have both := ker.trans (Scheme.IdealSheafData.ker_subschemeι (I ⊔ J)).symm
  let l := IsClosedImmersion.lift i (I ⊔ J).subschemeι both.le
  letI : IsIso l := IsClosedImmersion.isIso_lift i (I ⊔ J).subschemeι both
  have e : l ≫ D.subschemeι ≫ I.subschemeι ≫ p = (I ⊔ J).subschemeι ≫ p := calc
    _ = (l ≫ i) ≫ p := by simp [i]
    _ = _ := congrArg (fun t => t ≫ p) (IsClosedImmersion.lift_fac i (I ⊔ J).subschemeι both.le)
  exact dimensionTransport e inferInstance (RelativeDimension.comp_isOpenImmersion l _ next)

attribute [local instance] tripleProjection_proper tripleProjection_lfp

theorem flat_relativeDimension_of_regularCoefficient_unit {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q r s : polyGrading R 6 2) (unit : IsUnit (regularCoefficient q.val r.val s.val)) :
    Flat (tripleProjection q r s) ∧ RelativeDimension (tripleProjection q r s) 3 := by
  let p := projToSpecCoeff R 6
  let Q := ringEquationIdeal q
  let T := ringEquationIdeal r
  let U := ringEquationIdeal s
  letI : SmoothOfRelativeDimension 6 p := Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff R 6
  letI : Smooth p := SmoothOfRelativeDimension.smooth 6 p
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading R 6)) := LocallyOfFiniteType.isLocallyNoetherian p
  have all {K : Type u} [Field K] (h : R →+* K) := regularFieldCuts
    (mapEquation h q) (mapEquation h r) (mapEquation h s)
    (regularTriple_of_regularCoefficient_ne_zero _ _ _ (by
      change regularCoefficient (MvPolynomial.map h _) (MvPolynomial.map h _) (MvPolynomial.map h _) ≠ 0
      rw [regularCoefficient_map]
      exact (unit.map h).ne_zero))
  have first : Stacks.Divisors.IsRelativeEffectiveCartierDivisor p Q := by
    refine Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres p Q (equationPrincipal q) ?_
    intro a
    let K := (Spec (.of R)).residueField a
    let h : R →+* K := (Spec.preimage ((Spec (.of R)).fromSpecResidueField a)).hom
    have ambient : IsPullback (projModelMap 6 h) (projToSpecCoeff K 6) p ((Spec (.of R)).fromSpecResidueField a) := by
      have e : Spec.map (CommRingCat.ofHom h) = (Spec (.of R)).fromSpecResidueField a := Spec.map_preimage _
      exact e ▸ relativeAmbientSquare h
    exact cartierTransfer Q ambient.isoPullback.symm (projModelMap 6 h) (p.fiberι a)
      ambient.isoPullback_inv_fst _ (comap_ringEquationIdeal h q (mapEquation h q) rfl) (all h).1
  letI : Flat (Q.subschemeι ≫ p) := first.2
  have second := relativeNext Q r (fun K _ h => by
    change Stacks.Divisors.IsEffectiveCartierDivisor ((ringEquationIdeal (mapEquation h r)).comap
      ((ringEquationIdeal q).comap (projModelMap 6 h)).subschemeι)
    rw [comap_ringEquationIdeal h q (mapEquation h q) rfl]
    exact (all h).2.1)
  have dimP : RelativeDimension p 6 := relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp)
    (fun x => fiberDimensionAt_eq_of_smoothOfRelativeDimension p 6 x)
  have dimQ := relativeDimension_of_isRelativeEffectiveCartierDivisor p 5 dimP Q first
  obtain ⟨flat2,dim2⟩ := relative_step p Q T 4 dimQ second
  letI : Flat ((Q ⊔ T).subschemeι ≫ p) := flat2
  apply relative_step p (Q ⊔ T) U 3 dim2
  apply relativeNext (Q ⊔ T) s
  intro K _ h
  change Stacks.Divisors.IsEffectiveCartierDivisor ((ringEquationIdeal (mapEquation h s)).comap
    (((ringEquationIdeal q) ⊔ ringEquationIdeal r).comap (projModelMap 6 h)).subschemeι)
  rw [Scheme.IdealSheafData.comap_sup,comap_ringEquationIdeal h q (mapEquation h q) rfl,
    comap_ringEquationIdeal h r (mapEquation h r) rfl]
  exact (all h).2.2

end
end FanoThreefolds.PanelE.GenusFive.Family

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

namespace FanoThreefolds.PanelE.GenusFive.Family
universe u
attribute [local instance] MvPolynomial.gradedAlgebra tripleProjection_proper tripleProjection_lfp
noncomputable section

theorem smoothDimension_good {R : Type u} [CommRing R] [IsNoetherianRing R]
    (q r s : polyGrading R 6 2) (unit : IsUnit (regularCoefficient q.val r.val s.val)) :
    let f := tripleProjection q r s
    SmoothOfRelativeDimension 3 (f ∣_ SexticParameters.fullSmoothOpen f) := by
  intro f
  let U := SexticParameters.fullSmoothOpen f
  have dim := (flat_relativeDimension_of_regularCoefficient_unit q r s unit).2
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
    (RelativeDimension.comp_isOpenImmersion (⊤ : (ambientTriple q r s).subscheme.Opens).ι f dim) _ trivial


variable (k : Type u) [Field k]

def denominator : Coeff k :=
  regularCoefficient (universalForm k 0).val (universalForm k 1).val (universalForm k 2).val
abbrev ChartRing := Localization.Away (denominator k)
abbrev chartMap : Spec (.of (ChartRing k)) ⟶ Space k :=
  Spec.map (CommRingCat.ofHom (algebraMap (Coeff k) (ChartRing k)))
abbrev chartEquation (i : Fin 3) := mapEquation (algebraMap (Coeff k) (ChartRing k)) (universalForm k i)
abbrev chartProjection := tripleProjection (chartEquation k 0) (chartEquation k 1) (chartEquation k 2)
abbrev chartSmoothOpen := SexticParameters.fullSmoothOpen (chartProjection k)

def goodOpen : (Space k).Opens := ((chartSmoothOpen k).ι ≫ chartMap k).opensRange

theorem chartUnit : IsUnit (regularCoefficient (chartEquation k 0).val (chartEquation k 1).val (chartEquation k 2).val) := by
  change IsUnit (regularCoefficient (MvPolynomial.map _ _) (MvPolynomial.map _ _) (MvPolynomial.map _ _))
  rw [regularCoefficient_map]
  exact IsLocalization.Away.algebraMap_isUnit (denominator k)

theorem goodOpen_relativeSmooth :
    SmoothOfRelativeDimension 3 (familyMap k ∣_ goodOpen k) := by
  let α := chartMap k
  let f := familyMap k
  let h := chartProjection k
  let V := chartSmoothOpen k
  obtain ⟨v,sq⟩ := tripleBaseChange (algebraMap (Coeff k) (ChartRing k))
    (universalForm k 0) (universalForm k 1) (universalForm k 2) (chartEquation k 0) (chartEquation k 1) (chartEquation k 2) rfl rfl rfl
  have s : IsPullback ((h ⁻¹ᵁ V).ι ≫ v) (h ∣_ V) f (V.ι ≫ α) :=
    (isPullback_morphismRestrict h V).flip.paste_horiz sq
  let P : MorphismProperty Scheme.{u} := @SmoothOfRelativeDimension 3
  have localSmooth : P (h ∣_ V) :=
    smoothDimension_good _ _ _ (chartUnit k)
  have pulled : P (pullback.snd f (V.ι ≫ α)) := by
    have transported : P (s.isoPullback.inv ≫ (h ∣_ V)) :=
      (P.cancel_left_of_respectsIso s.isoPullback.inv (h ∣_ V)).mpr localSmooth
    exact (congrArg (fun m : pullback f (V.ι ≫ α) ⟶ _ => P m)
      s.isoPullback_inv_snd).mp transported
  exact (P.arrow_mk_iso_iff (morphismRestrictOpensRange f (V.ι ≫ α))).mpr pulled

variable {K : Type u} [Field K] [Algebra k K]

theorem specialized_denominator (q r s : polyGrading K 6 2) :
    specialize k q r s (denominator k) = regularCoefficient q.val r.val s.val := by
  obtain ⟨a,b,c⟩ := specialize_forms k q r s
  unfold denominator
  rw [← regularCoefficient_map,a,b,c]

private theorem unitOfMem (q r s : polyGrading K 6 2)
    (mem : point k q r s (IsLocalRing.closedPoint K) ∈ goodOpen k) :
    IsUnit (specialize k q r s (denominator k)) := by
  obtain ⟨y,hy⟩ := mem
  have inz : point k q r s (IsLocalRing.closedPoint K) ∈ (chartMap k).opensRange :=
    ⟨(chartSmoothOpen k).ι y,hy⟩
  change point k q r s (IsLocalRing.closedPoint K) ∈
    (Spec.map (CommRingCat.ofHom (algebraMap (Coeff k) (ChartRing k)))).opensRange at inz
  rw [Scheme.Hom.opensRange_localizationAway (R := .of (Coeff k)) (denominator k)] at inz
  change specialize k q r s (denominator k) ∉ IsLocalRing.maximalIdeal K at inz
  exact isUnit_iff_ne_zero.mpr (by simpa only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] using inz)

/-- On the resultant chart, the projective family's parameter open checks smoothness
of the actual intersection, even if the original projective quadric was singular. -/
theorem point_mem_iff (q r s : polyGrading K 6 2)
    (unit : IsUnit (specialize k q r s (denominator k))) :
    point k q r s (IsLocalRing.closedPoint K) ∈ goodOpen k ↔ Smooth (tripleProjection q r s) := by
  let θ : ChartRing k →+* K := IsLocalization.Away.lift (denominator k) unit
  let a := Spec.map (CommRingCat.ofHom θ)
  let α := chartMap k
  let V := chartSmoothOpen k
  have comp : θ.comp (algebraMap (Coeff k) (ChartRing k)) = specialize k q r s :=
    IsLocalization.Away.lift_comp (denominator k) unit
  have tri : a ≫ α = point k q r s := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg (fun h : Coeff k →+* K => Spec.map (CommRingCat.ofHom h)) comp
  have eqs := specialize_forms k q r s
  have ma : MvPolynomial.map θ (chartEquation k 0).val = q.val := by
    change MvPolynomial.map θ (MvPolynomial.map _ _) = _
    rw [MvPolynomial.map_map,comp,eqs.1]
  have mb : MvPolynomial.map θ (chartEquation k 1).val = r.val := by
    change MvPolynomial.map θ (MvPolynomial.map _ _) = _
    rw [MvPolynomial.map_map,comp,eqs.2.1]
  have mc : MvPolynomial.map θ (chartEquation k 2).val = s.val := by
    change MvPolynomial.map θ (MvPolynomial.map _ _) = _
    rw [MvPolynomial.map_map,comp,eqs.2.2]
  obtain ⟨t,sq⟩ := tripleBaseChange θ (chartEquation k 0) (chartEquation k 1) (chartEquation k 2) q r s ma mb mc
  letI : Flat (chartProjection k) := (flat_relativeDimension_of_regularCoefficient_unit _ _ _ (chartUnit k)).1
  have loc := SexticParameters.smoothOpen_field_fibre (chartProjection k) a t (tripleProjection q r s) sq
  rw [← loc, ← tri]
  change α (a (IsLocalRing.closedPoint K)) ∈ Set.range (fun z : V => α (V.ι z)) ↔ _
  constructor
  · rintro ⟨z,hz⟩
    have eq := α.isOpenEmbedding.injective hz
    exact eq ▸ z.property
  · intro hx
    exact ⟨⟨a (IsLocalRing.closedPoint K),hx⟩,rfl⟩


theorem regularTriple_of_mem_goodOpen (q r s : polyGrading K 6 2)
    (hm : point k q r s (IsLocalRing.closedPoint K) ∈ goodOpen k) : RegularTriple q r s := by
  have h := unitOfMem k q r s hm
  exact regularTriple_of_regularCoefficient_ne_zero q r s ((specialized_denominator k q r s) ▸ h.ne_zero)

theorem smooth_of_mem_goodOpen (q r s : polyGrading K 6 2)
    (hm : point k q r s (IsLocalRing.closedPoint K) ∈ goodOpen k) : Smooth (tripleProjection q r s) :=
  (point_mem_iff k q r s (unitOfMem k q r s hm)).mp hm

theorem example_mem_goodOpen [CharZero k] :
    point k (exampleForm k 0) (exampleForm k 1) (exampleForm k 2) (IsLocalRing.closedPoint k) ∈ goodOpen k := by
  have unit : IsUnit (specialize k (exampleForm k 0) (exampleForm k 1) (exampleForm k 2) (denominator k)) := by
    rw [specialized_denominator]
    exact isUnit_iff_ne_zero.mpr (example_regularCoefficient_ne_zero k)
  exact (point_mem_iff k _ _ _ unit).mpr (example_smooth k)

end
end FanoThreefolds.PanelE.GenusFive.Family

end

