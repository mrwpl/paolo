import DelPezzo.GeneralPositionOpenChartFamily
import DelPezzo.GeneralPositionOpenChartPoints
import DelPezzo.GeneralPositionOpenChartOrder
import DelPezzo.GeneralPositionOpenLinearRows
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import DelPezzo.BlowupCriterionEquations
import FanoThreefolds.DoubleSolidConstructionFermat
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import FanoThreefolds.PanelBLinearSubstitution
import DelPezzo.CubicLinesEmbeddingCoordinates
import FanoThreefolds.PanelBMarkedExceptional
import DelPezzo.BlowupCriterion
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPrimeDivisor
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback

section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open DelPezzo DelPezzo.PlaneConfiguration
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveChart (dehomCoeff)

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- Trivialize the three evaluation fibres independently. Noncollinearity
identifies all linear forms with their three scalar values, over the original field.
The same algebra maps read the zero locus of a form of any degree. -/
theorem plane_mark_evaluations {k : Type u} [Field k] [IsAlgClosed k]
    (T : Finset (AlgebraicGeometry.Proj (polyGrading k 2)))
    (points : ∀ p ∈ T, IsClosed ({p} : Set (AlgebraicGeometry.Proj (polyGrading k 2))))
    (card : T.card = 3) (general : PlaneGeneralPosition k T) (p : Fin 3 ≃ T) :
    ∃ (v : Fin 3 → MvPolynomial (Fin 3) k →ₐ[k] k) (e : polyGrading k 2 1 ≃ₗ[k] (Fin 3 → k)),
      (∀ (i : Fin 3) (F : polyGrading k 2 1), v i F.val = e F i) ∧
      ∀ (i : Fin 3) (d : ℕ) (F : polyGrading k 2 d),
        (p i).val ∈ (planeEquationIdeal k F).support ↔ v i F.val = 0 := by
  classical
  let π := projToSpecCoeff k 2
  letI : IsProjectiveVariety k π := (polynomialPlane_isSmoothProjectiveIntegralSurface k).1
  let q (i : Fin 3) : Point k := Over.homMk
    (pointOfClosedPoint π (p i).val (points _ (p i).property))
    (pointOfClosedPoint_comp π _ _)
  have value_eq (i) : value k (q i) = (p i).val :=
    pointOfClosedPoint_apply π _ _ (IsLocalRing.closedPoint k)
  obtain ⟨a, ha⟩ := exists_mem_patch k q
  have chart := (mem_patch_iff k a q).1 ha
  let y (i) := chartCoords k (q i) (a i) (chart i)
  let v (i : Fin 3) : MvPolynomial (Fin 3) k →ₐ[k] k :=
    (MvPolynomial.aeval (y i)).comp (MvPolynomial.aeval (fun j =>
      (finSuccEquiv' (a i) j).elim 1 (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k)))
  have read (i : Fin 3) (d : ℕ) (F : polyGrading k 2 d) :
      (p i).val ∈ (planeEquationIdeal k F).support ↔ v i F.val = 0 := by
    rw [← value_eq i, mem_planeEquation_support_iff_eval k (q i) (a i) (chart i)
      (chartPrime_asIdeal k (q i) (a i) (chart i)) F, Stacks.ProjectiveChart.dehomCoeff_eq_aeval] <;> rfl
  let ev : polyGrading k 2 1 →ₗ[k] (Fin 3 → k) :=
    LinearMap.pi fun i => (v i).toLinearMap.comp (polyGrading k 2 1).subtype
  have inj : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro F van
    by_contra ne
    have nF : F.val ≠ 0 := fun eq => ne (Subtype.ext eq)
    apply general.1 F nF T (le_refl _) card
    intro x hx
    obtain ⟨i, hi⟩ := p.surjective (⟨x,hx⟩ : T)
    rw [← show (p i).val = x from congrArg Subtype.val hi]
    exact (read i 1 F).2 (congrFun van i)
  have dim : Module.finrank k (polyGrading k 2 1) = Module.finrank k (Fin 3 → k) := by
    change Module.finrank k (homogeneousSubmodule (Fin 3) k 1) = _
    rw [MvPolynomial.finrank_homogeneousSubmodule]
    simp <;> decide
  let e := LinearEquiv.ofBijective ev
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).1 inj⟩
  exact ⟨v, e, fun _ _ => rfl, read⟩

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial DelPezzo
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- A smooth conic meeting just the first of the three coordinate points. -/
noncomputable def markingConic (k : Type u) [Field k] : polyGrading k 2 2 :=
  ⟨X 0 * X 1 + X 1 ^ 2 + X 2 ^ 2, (mem_homogeneousSubmodule _ _).2 <| by
    have h (j : Fin 3) := isHomogeneous_X k j
    simpa using (((h 0).mul (h 1)).add ((h 1).pow 2)).add ((h 2).pow 2)⟩

theorem markingConic_nonzero (k : Type u) [Field k] : (markingConic k).val ≠ 0 := by
  intro eq
  have v := congrArg (eval (Pi.single (1 : Fin 3) (1 : k))) eq
  simp [markingConic, Pi.single_apply] at v

theorem markingConic_smooth (k : Type u) [Field k] [CharZero k] :
    Smooth ((planeEquationIdeal k (markingConic k)).subschemeι ≫ projToSpecCoeff k 2) := by
  classical
  let F := markingConic k
  let J := planeEquationIdeal k F
  let I : Ideal (MvPolynomial (Fin 3) k) :=
    Ideal.span (insert F.val (Set.range fun j => pderiv j F.val))
  have partial_mem (j : Fin 3) : pderiv j F.val ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have p₀ : pderiv (0 : Fin 3) F.val = X 1 := by
    simp [F, markingConic, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply, smul_eq_mul]
  have p₁ : pderiv (1 : Fin 3) F.val = X 0 + 2 * X 1 := by
    simp [F, markingConic, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply, smul_eq_mul] <;> ring
  have p₂ : pderiv (2 : Fin 3) F.val = 2 * X 2 := by
    simp [F, markingConic, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply, smul_eq_mul] <;> ring
  have x₁ : X (1 : Fin 3) ∈ I := p₀ ▸ partial_mem 0
  have x₀ : X (0 : Fin 3) ∈ I := by
    have t : X 0 + 2 * X 1 ∈ I := p₁ ▸ partial_mem 1
    simpa using I.sub_mem t (I.mul_mem_left 2 x₁)
  have x₂ : X (2 : Fin 3) ∈ I := by
    have hx : X (2 : Fin 3) = C (2 : k)⁻¹ * pderiv (2 : Fin 3) F.val := by
      rw [p₂, ← mul_assoc, ← (map_ofNat (C : k →+* MvPolynomial (Fin 3) k) 2),
        ← C_mul, inv_mul_cancel₀ (by norm_num), C_1, one_mul]
    rw [hx]
    exact I.mul_mem_left _ (partial_mem 2)
  apply Stacks.ProjectiveChart.smooth_of_ker_eq_zeroScheme F J.subschemeι
    (Scheme.IdealSheafData.ker_subschemeι J)
  intro j
  refine ⟨1, ?_⟩
  rw [pow_one]
  fin_cases j
  · exact x₀
  · exact x₁
  · exact x₂

/-- Nonempty connectedness follows from the actual hypersurface exact sequence;
smoothness then gives integrality of the closed curve. -/
theorem markingConic_integral (k : Type u) [Field k] [CharZero k] :
    IsIntegral (planeEquationIdeal k (markingConic k)).subscheme := by
  let F := markingConic k
  let J := planeEquationIdeal k F
  let s := J.subschemeι ≫ projToSpecCoeff k 2
  obtain ⟨e⟩ := nonempty_structureSheafCohomologyIsoTwistCohomologyZero k 2 0 2
    J.subschemeι F (markingConic_nonzero k) (Scheme.IdealSheafData.ker_subschemeι J)
    (isZero_twistCohomology k 2 _ 0 (by omega)) (isZero_twistCohomology k 2 _ 1 (by omega))
  have rank : Module.finrank k (cohomologyOverField k s
      (_root_.SheafOfModules.unit J.subscheme.ringCatSheaf) 0) = 1 :=
    ((structureSheafCohomologyIsoCohomologyOverField k s 0).symm ≪≫ e ≪≫
      twistCohomologyZeroIsoCoeff k 2).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  letI : Algebra k Γ(J.subscheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  letI := isIso_globalSections_of_finrank_eq_one s
    ((finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans rank)
  letI : ConnectedSpace J.subscheme := connectedSpace_of_isIso_globalSections k s
  letI : Smooth s := markingConic_smooth k
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial DelPezzo
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

private theorem markingPlaneIso {k : Type u} [Field k]
    (f : AlgebraicGeometry.Proj (polyGrading k 2) ⟶ AlgebraicGeometry.Proj (polyGrading k 2))
    [IsClosedImmersion f] : IsIso f := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 2
  have hd := (polynomialPlane_isSmoothProjectiveIntegralSurface k).2.2
  have full : Set.range f.base = Set.univ := by
    by_contra ne
    have lt := topologicalKrullDim_lt_of_isClosed_ne_univ f.isClosedEmbedding.isClosed_range ne
      (by rw [show topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 2)) = 2 from hd]
          exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    exact (lt_irrefl _) ((topologicalKrullDim_range_eq f) ▸ lt)
  letI : Surjective f := ⟨Set.range_eq_univ.mp full⟩
  exact isIso_of_isClosedImmersion_of_surjective f

private theorem markingConic_change {k : Type u} [Field k] [CharZero k]
    (a : Fin 3 → LinearSection.One k 2) (span : Submodule.span k (Set.range a) = ⊤) :
    let F := LinearSection.restrictForm a (markingConic k)
    IsIntegral (planeEquationIdeal k F).subscheme ∧
      Smooth ((planeEquationIdeal k F).subschemeι ≫ projToSpecCoeff k 2) := by
  let f := LinearSection.embedding a span
  letI : IsIso f := markingPlaneIso f
  let J := planeEquationIdeal k (markingConic k)
  have eq : J.comap f = planeEquationIdeal k (LinearSection.restrictForm a (markingConic k)) :=
    LinearSection.equation_comap a span (markingConic k)
  dsimp only
  rw [← eq]
  let e := J.comapIso f ≪≫ asIso (pullback.snd f J.subschemeι)
  let s := projToSpecCoeff k 2
  letI : IsIntegral J.subscheme := markingConic_integral k
  letI : Smooth (J.subschemeι ≫ s) := markingConic_smooth k
  have tri : e.hom ≫ J.subschemeι = (J.comap f).subschemeι ≫ f := by
    change ((J.comapIso f).hom ≫ pullback.snd f J.subschemeι) ≫ J.subschemeι = _
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, J.comapIso_hom_fst]
  have overField : e.hom ≫ (J.subschemeι ≫ s) = (J.comap f).subschemeι ≫ s := by
    rw [← Category.assoc, tri, Category.assoc, LinearSection.embedding_over]
  exact ⟨IsIntegral.of_isIso e.inv, overField ▸
    (inferInstance : Smooth (e.hom ≫ (J.subschemeι ≫ s)))⟩

/-- Through a specified one of three noncollinear ordered closed points of the plane,
there is an actual smooth integral degree-two equation avoiding the other two. -/
theorem exists_marking_conic {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (T : Finset (AlgebraicGeometry.Proj (polyGrading k 2)))
    (points : ∀ p ∈ T, IsClosed ({p} : Set (AlgebraicGeometry.Proj (polyGrading k 2))))
    (card : T.card = 3) (general : PlaneGeneralPosition k T) (p : Fin 3 ≃ T) :
    ∃ F : polyGrading k 2 2, F.val ≠ 0 ∧ IsIntegral (planeEquationIdeal k F).subscheme ∧
      Smooth ((planeEquationIdeal k F).subschemeι ≫ projToSpecCoeff k 2) ∧
      ∀ x ∈ T, x ∈ (planeEquationIdeal k F).support ↔ x = (p 0).val := by
  classical
  obtain ⟨v,e,linear,read⟩ := plane_mark_evaluations T points card general p
  let basis := (Pi.basisFun k (Fin 3)).map e.symm
  let a (j : Fin 3) : LinearSection.One k 2 := basis j
  have span : Submodule.span k (Set.range a) = ⊤ := basis.span_eq
  let F := LinearSection.restrictForm a (markingConic k)
  have entry (i j : Fin 3) : v i (a j).val = Pi.single (M := fun _ : Fin 3 => k) j (1 : k) i := by
    rw [linear]
    change e (e.symm ((Pi.basisFun k (Fin 3)) j)) i = _
    rw [e.apply_symm_apply, Pi.basisFun_apply]
  have value (i : Fin 3) : v i F.val = if i = 0 then 0 else 1 := by
    change v i (LinearSection.substitution a (X 0 * X 1 + X 1 ^ 2 + X 2 ^ 2)) = _
    simp only [map_add, map_mul, map_pow, LinearSection.substitution_X, entry]
    fin_cases i <;> simp [Pi.single_apply]
  have nonzero : F.val ≠ 0 := by
    intro z
    have eq := value 1
    simp [z] at eq
  obtain ⟨integral, smooth⟩ := markingConic_change a span
  refine ⟨F, nonzero, integral, smooth, ?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := p.surjective (⟨x,hx⟩ : T)
  rw [← show (p i).val = x from congrArg Subtype.val hi, read i 2 F, value]
  have iff : (p i).val = (p 0).val ↔ i = 0 :=
    ⟨fun h => p.injective (Subtype.ext h), fun h => by rw [h]⟩
  by_cases h : i = 0 <;> simp [h, iff]

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory DelPezzo
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

theorem prime_mark_cartier {k : Type u} [Field k] {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (P : MMP.Mori.PrimeDivisor S) : IsEffectiveCartierDivisor P.idealSheaf := by
  letI : IsProjectiveVariety k s := hS.1
  letI : MMP.Mori.IsVariety k s := hS.1.toIsVariety
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  exact MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme
    ((MMP.Mori.isSmoothScheme_iff s).2 hS.2.1) P

theorem prime_mark_class {k : Type u} [Field k] {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (P : MMP.Mori.PrimeDivisor S) :
    @picardClass S P.idealSheaf (prime_mark_cartier s hS P) = geometricLineClass s hS P := by
  letI : IsProjectiveVariety k s := hS.1
  letI : MMP.Mori.IsVariety k s := hS.1.toIsVariety
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  let sm := (MMP.Mori.isSmoothScheme_iff s).2 hS.2.1
  letI := prime_mark_cartier s hS P
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm (Finsupp.single P 1)
  obtain ⟨e⟩ := MMP.Threefold.Resolution.nonempty_divisorialSheaf_single_iso_invertibleSheaf'
    P (prime_mark_cartier s hS P) cart
  exact (Scheme.picardClass_eq_iff S _ _ _ _).2 ⟨e.symm⟩

/-- An integral square-three, anticanonical-degree-five residual determines the
complementary actual exceptional curve, including its degree and divisor class. -/
theorem marked_six_of_integral_residual {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (h6 : CanonicalSquareIs s 6)
    (R : MMP.Mori.PrimeDivisor S)
    (square : CubicPicard.form s hS (geometricLineClass s hS R) (geometricLineClass s hS R) = 3)
    (degree : CubicPicard.form s hS (CubicPicard.canonical s hS) (geometricLineClass s hS R) = -5) :
    ∃ L : ExceptionalPrimes s hS, L.val ≠ R ∧
      ∃ (hL : IsEffectiveCartierDivisor L.val.idealSheaf) (hR : IsEffectiveCartierDivisor R.idealSheaf),
        @picardClass S L.val.idealSheaf hL + @picardClass S R.idealSheaf hR = -CubicPicard.canonical s hS ∧
        CubicPicard.form s hS (-CubicPicard.canonical s hS) (@picardClass S L.val.idealSheaf hL) = 1 := by
  classical
  letI : IsProjectiveVariety k s := hS.1
  letI : MMP.Mori.IsVariety k s := hS.1.toIsVariety
  letI : IsProper s := isProper_of_isProjectiveMorphism _ hS.1.isProjective
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  let b := CubicPicard.form s hS
  let ω := CubicPicard.canonical s hS
  let r := geometricLineClass s hS R
  let d := -ω - r
  obtain ⟨f, form, canon⟩ := three_coordinates s hS ha h6
  have kk : b ω ω = 6 := by
    change CubicPicard.form s hS (CubicPicard.canonical s hS) (CubicPicard.canonical s hS) = 6
    rw [← canon, form]
    norm_num [Fin.sum_univ_succ]
  have rr : b r r = 3 := square
  have kr : b ω r = -5 := degree
  have rk : b r ω = -5 := (surfacePicardForm_comm s hS.2.2.le r ω).trans kr
  have dd : b d d = -1 := by
    simp only [d, map_sub, map_neg, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, kk, rk, kr, rr] <;> norm_num
  have kd : b ω d = -1 := by
    simp only [d, map_sub, map_neg, kk, kr] <;> norm_num
  have criterion : (∃ P, geometricLineClass s hS P = d ∧ MMP.Mori.IsMinusOneCurve s P) ↔
      b d d = -1 ∧ b ω d = -1 :=
    (exceptionalClassStatement_proved k S s hS ((surface_anticanonical_iff_intrinsic s hS).2 ha) d).1
  obtain ⟨L, cl, exc⟩ := criterion.2 ⟨dd, kd⟩
  have ne : L ≠ R := by
    intro eq
    have a : b ω r = -1 := by
      change b ω (geometricLineClass s hS R) = -1
      rw [← eq, cl, kd]
    omega
  refine ⟨⟨L, exc⟩, ne, prime_mark_cartier s hS L, prime_mark_cartier s hS R, ?_, ?_⟩
  · rw [prime_mark_class s hS L, prime_mark_class s hS R, cl]
    exact sub_add_cancel (-ω) r
  · rw [prime_mark_class s hS L, cl]
    change b (-ω) d = 1
    rw [map_neg, AddMonoidHom.neg_apply, kd] <;> norm_num

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory DelPezzo DelPezzo.BlowupCriterion
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (Divisor)

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- The strict transform of an integral conic through only one of the three
ordinary centres has self-intersection three and canonical degree minus five.
The returned isomorphism is over the plane's original coefficient field. -/
theorem exists_marking_conic_transform {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (T : Finset (AlgebraicGeometry.Proj (polyGrading k 2)))
    (points : ∀ p ∈ T, IsClosed ({p} : Set (AlgebraicGeometry.Proj (polyGrading k 2))))
    (card : T.card = 3) (general : PlaneGeneralPosition k T) :
    let I := OrdinaryCentres.finiteIdeal T (OrdinaryCentres.closed_finset T points)
    ∃ (B : CastelnuovoSurface k) (e : B.X ≅ blowUp I) (R : MMP.Mori.PrimeDivisor B.X),
      e.hom ≫ blowUpToBase I ≫ projToSpecCoeff k 2 = B.s ∧
      CubicPicard.form B.s B.surface (geometricLineClass B.s B.surface R)
        (geometricLineClass B.s B.surface R) = 3 ∧
      CubicPicard.form B.s B.surface (CubicPicard.canonical B.s B.surface)
        (geometricLineClass B.s B.surface R) = -5 := by
  classical
  let A := polynomialPlaneSurface k
  letI : IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  let p : Fin 3 ≃ T := (Finset.equivFinOfCardEq card).symm
  obtain ⟨F, hF, hfInt, _, through⟩ := exists_marking_conic T points card general p
  let J := planeEquationIdeal k F
  letI : IsIntegral J.subscheme := hfInt
  let C := AlgebraicGeometry.PrimeDivisor.ofEffectiveCartier J (planeEquation_cartier k F hF)
  have d : planePrimeDegree k C = 2 :=
    planePrimeDegree_eq_of_class k C (planeEquation_picardClass k F hF)
  let q := (p 0).val
  have hq : q ∈ T := (p 0).property
  obtain ⟨K, hK⟩ := A.exists_canonicalRepresentative
  obtain ⟨B, g, e, L, overBase, he, hL, _, lift⟩ := exists_finite_prime_model A K hK T points
  obtain ⟨R, data⟩ := lift C
  have away (x) (hx : x ∈ T) (ne : x ≠ q) : planeMultiplicity k C x = 0 := by
    have off : x ∉ C.support := fun hx' => ne ((through x hx).1 hx')
    simp [planeMultiplicity, MMP.Mori.PrimeDivisor.multiplicityAt_eq_zero_of_notMem C off]
  have marked : q ∈ C.support := (through q hq).2 rfl
  have lowerNat : 1 ≤ (MMP.Mori.PrimeDivisor.multiplicityAt C q).toNat :=
    (prime_stalk_le_pow_iff k C q 1).1 (by
      rw [pow_one]
      exact C.idealSheaf.stalkIdeal_le_maximalIdeal_of_mem_support marked)
  have lower : 1 ≤ planeMultiplicity k C q := by
    change (1 : ℤ) ≤ ((MMP.Mori.PrimeDivisor.multiplicityAt C q).toNat : ℤ)
    exact_mod_cast lowerNat
  have only : (∑ x ∈ T, planeMultiplicity k C x * (planeMultiplicity k C x - 1)) =
      planeMultiplicity k C q * (planeMultiplicity k C q - 1) :=
    Finset.sum_eq_single_of_mem q hq (fun x hx ne => by simp [away x hx ne])
  have upper := primeTransform_genus_bound hK hL data
  rw [only, d] at upper
  norm_num at upper
  have m : planeMultiplicity k C q = 1 := by
    by_contra ne
    have pos : 0 < planeMultiplicity k C q * (planeMultiplicity k C q - 1) :=
      mul_pos (by omega) (by omega)
    exact (not_lt_of_ge upper) pos
  have total : T.sum (planeMultiplicity k C) = 1 :=
    (Finset.sum_eq_single_of_mem q hq (fun x hx ne => away x hx ne)).trans m
  have squares : (∑ x ∈ T, (planeMultiplicity k C x)^2) = 1 := by
    rw [Finset.sum_eq_single_of_mem q hq (fun x hx ne => by simp [away x hx ne]), m]
    norm_num
  obtain ⟨can, _, square⟩ := primeTransform_plane_intersections hK data
  letI : IsProjectiveVariety k B.s := B.surface.1
  letI : MMP.Mori.IsVariety k B.s := B.surface.1.toIsVariety
  letI : Smooth B.s := B.surface.2.1
  letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
  letI : IsNormal B.X := isNormal_of_isRegular B.X (isRegular_of_smooth_over_field B.s)
  letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
  let sm := (MMP.Mori.isSmoothScheme_iff B.s).2 B.surface.2.1
  let Z : Divisor B.X := Finsupp.single R 1
  have kk : surfaceDivisorClass B.s sm L = CubicPicard.canonical B.s B.surface :=
    surfaceDivisorClass_canonical B.s sm B.surface.2.2 hL
  refine ⟨B,e,R,(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.s) he).trans overBase),?_,?_⟩
  · have eq := (B.surfacePicardForm_divisors Z Z).trans ((B.divisorPair_single_eq_primeDegree R Z).trans square)
    change CubicPicard.form B.s B.surface (geometricLineClass B.s B.surface R)
      (geometricLineClass B.s B.surface R) = (planePrimeDegree k C)^2 - ∑ x ∈ T, (planeMultiplicity k C x)^2 at eq
    simpa [d, squares] using eq
  · rw [← kk]
    have eq := (B.surfacePicardForm_divisors L Z).trans ((B.divisorPair_comm L Z).trans
      ((B.divisorPair_single_eq_primeDegree R L).trans can))
    change CubicPicard.form B.s B.surface (surfaceDivisorClass B.s sm L)
      (geometricLineClass B.s B.surface R) = -3 * planePrimeDegree k C + T.sum (planeMultiplicity k C) at eq
    simpa [d, total] using eq

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DelPezzo
open Stacks.Divisors
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelB.DegreeBound.HighDegree

/-- The degree-six reference surface has a reducible anticanonical section with
two distinct integral Cartier components. Its marked component is an actual
exceptional curve of anticanonical degree one over the original field. -/
theorem exists_degree_six_surface_mark {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {S : Scheme.{u}} (s : S ⟶ Spec (.of k)) (hS : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (h6 : CanonicalSquareIs s 6) :
    ∃ (L : ExceptionalPrimes s hS) (R : MMP.Mori.PrimeDivisor S), L.val ≠ R ∧
      ∃ (hL : IsEffectiveCartierDivisor L.val.idealSheaf) (hR : IsEffectiveCartierDivisor R.idealSheaf),
        @picardClass S L.val.idealSheaf hL + @picardClass S R.idealSheaf hR = -CubicPicard.canonical s hS ∧
        CubicPicard.form s hS (-CubicPicard.canonical s hS) (@picardClass S L.val.idealSheaf hL) = 1 := by
  classical
  letI : IsProjectiveVariety k s := hS.1
  letI : IsIntegral S := hS.1.toIsVariety.toIsIntegral
  letI : Smooth s := hS.2.1
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal S := isNormal_of_isRegular S (isRegular_of_smooth_over_field s)
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have nonquadric : ¬IsSplitQuadricOver s := fun q => by
    have eq := canonicalSquareIs_unique s h6 (classification_of_split_quadric s hS q).2
    omega
  obtain ⟨T,model⟩ := classification_plane_model_of_not_split s hS ha nonquadric
  have card : T.card = 3 := by
    have eq := canonicalSquareIs_unique s h6 (classification_of_plane_model s hS T model).2
    omega
  obtain ⟨_, general, points, e₀, baseTriangle⟩ := model
  let blowBase := blowUpToBase (OrdinaryCentres.finiteIdeal T (OrdinaryCentres.closed_finset T points)) ≫
    projToSpecCoeff k 2
  obtain ⟨B, eB, Q, overB, sq, deg⟩ := exists_marking_conic_transform T points card general
  let e := e₀ ≪≫ eB.symm
  have invTri : eB.inv ≫ B.s = blowBase := eB.inv_comp_eq.mpr overB.symm
  have triangle : e.hom ≫ B.s = s := by
    change (e₀.hom ≫ eB.inv) ≫ B.s = s
    rw [Category.assoc, invTri]
    exact baseTriangle
  letI : IsProjectiveVariety k B.s := B.surface.1
  letI : IsIntegral B.X := B.surface.1.toIsVariety.toIsIntegral
  let J := Q.idealSheaf
  letI hJ : IsEffectiveCartierDivisor J := prime_mark_cartier B.s B.surface Q
  letI : IsIntegral J.subscheme := Q.integral
  let I := J.comap e.hom
  letI hI : IsEffectiveCartierDivisor I := isPullbackDefined_of_flat e.hom J hJ
  let eQ : I.subscheme ≅ J.subscheme := J.comapIso e.hom ≪≫ asIso (pullback.snd e.hom J.subschemeι)
  letI : IsIntegral I.subscheme := IsIntegral.of_isIso eQ.inv
  let R := AlgebraicGeometry.PrimeDivisor.ofEffectiveCartier I hI
  let g := Stacks.Picard.schemePullbackClassHom e.hom
  have pullR : g (geometricLineClass B.s B.surface Q) = geometricLineClass s hS R :=
    (congrArg g (prime_mark_class B.s B.surface Q)).symm.trans
      ((schemePullbackClass_picardClass e.hom J).trans (prime_mark_class s hS R))
  have pullK : g (CubicPicard.canonical B.s B.surface) = CubicPicard.canonical s hS :=
    CubicPicard.pullbackClass_of_iso e.hom (DelPezzo.canonicalBundle B.s) (DelPezzo.canonicalBundle s) _ _
      (canonicalBundle_isoPullback s B.s e triangle)
  have pair (x y : Stacks.Picard.ofScheme B.X) :
      CubicPicard.form s hS (g x) (g y) = CubicPicard.form B.s B.surface x y :=
    surfacePicardForm_pullback B.s s e.hom triangle B.surface.2.2 hS.2.2
      (degreeOver_eq_one_of_birational _ (MMP.Mori.isBirationalMorphism_of_isIso _)) x y
  have square : CubicPicard.form s hS (geometricLineClass s hS R) (geometricLineClass s hS R) = 3 :=
    (congrArg₂ (fun x y => CubicPicard.form s hS x y) pullR.symm pullR.symm).trans
      ((pair _ _).trans sq)
  have degree : CubicPicard.form s hS (CubicPicard.canonical s hS) (geometricLineClass s hS R) = -5 :=
    (congrArg₂ (fun x y => CubicPicard.form s hS x y) pullK.symm pullR.symm).trans
      ((pair _ _).trans deg)
  obtain ⟨L,ne,hL,hR,sum,one⟩ := marked_six_of_integral_residual s hS ha h6 R square degree
  exact ⟨L,R,ne,hL,hR,sum,one⟩

end FanoThreefolds.PanelB.DegreeBound.HighDegree
end

