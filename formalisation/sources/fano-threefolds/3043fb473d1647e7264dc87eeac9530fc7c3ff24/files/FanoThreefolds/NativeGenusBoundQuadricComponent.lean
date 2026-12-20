import FanoThreefolds.NativeGenusBoundProjection
import FanoThreefolds.NativeGenusBoundImageQuadrics

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelE.QuadricNet (equationIdeal_le_iff_chart)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Projection
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] {Y : Scheme.{u}} {n : ℕ}

set_option maxHeartbeats 520000 in
/-- Any prime strictly below the generic image prime of the embedded
threefold has height at most n+2. Normalizing a nonempty chart gives
a second strict inclusion above the generic image prime. -/
theorem proper_subprime_height [IsIntegral Y]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (dim : topologicalKrullDim Y = 3)
    (nd : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k (n+6)) 1)))
    (Q : Ideal (MvPolynomial (Fin (n+7)) k)) [Q.IsPrime]
    (lt : Q < (j (genericPoint Y)).asHomogeneousIdeal.toIdeal) :
    Q.height ≤ ((n+2 : ℕ) : ℕ∞) := by
  classical
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (j ≫ projToSpecCoeff k (n+6))
  let η := j (genericPoint Y)
  let P := η.asHomogeneousIdeal.toIdeal
  letI : P.IsPrime := η.isPrime
  have covered : genericPoint Y ∈ ⨆ i, subschemeChart j i := by
    rw [iSup_subschemeChart_eq_top]
    trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp covered
  letI : Nonempty (subschemeChart j i) := ⟨⟨genericPoint Y,hi⟩⟩
  let A : Type u := Γ(Y,subschemeChart j i)
  letI : Algebra k A :=
    (projectionChartCoefficients (j ≫ projToSpecCoeff k (n+6)) (subschemeChart j i)).hom.toAlgebra
  let τ : MvPolynomial (Fin (n+7)) k →+* A := (chartPresentation j i).comp (dehomCoeff k i)
  have scalar (r : k) : τ (C r) = algebraMap k A r := chart_scalar j i r
  let φ : MvPolynomial (Fin (n+7)) k →ₐ[k] A := { τ with commutes' := scalar }
  have onto : Function.Surjective φ :=
    (chartPresentation_surjective j i).comp (dehom_surjective k i)
  have unit : φ (X i) = 1 :=
    (congrArg (chartPresentation j i) (dehomCoeff_X_self k i)).trans (map_one (chartPresentation j i))
  let R := RingHom.ker φ
  letI : R.IsPrime := RingHom.ker_isPrime φ
  have strict : P < R := by
    apply lt_of_le_not_ge
    · intro a ha
      rw [← MvPolynomial.sum_homogeneousComponent a]
      apply Ideal.sum_mem
      intro d _
      let F : polyGrading k (n+6) d := ⟨homogeneousComponent d a,homogeneousComponent_mem d a⟩
      have hf : F.val ∈ P := homogeneousComponent_mem_of_mem η.asHomogeneousIdeal.isHomogeneous ha d
      exact RingHom.mem_ker.mpr (show φ F.val = 0 from
        (equationIdeal_le_iff_chart j i F).mp (equation_of_generic j d F hf))
    · intro le
      have r : X i - 1 ∈ R := RingHom.mem_ker.mpr (by rw [map_sub,unit,map_one,sub_self])
      have deg : (X i - 1 : MvPolynomial (Fin (n+7)) k).totalDegree ≤ 1 := by
        apply (totalDegree_sub _ _).trans
        simp
      have eq := lowDegree_zero_of_mem_genericPrime j nd _ (le r) deg
      have h := congrArg (constantCoeff : MvPolynomial (Fin (n+7)) k →+* k) eq
      simpa using h
  have chart : R.height + (3 : ℕ∞) = ((n+7 : ℕ) : ℕ∞) :=
    chart_height_add_dimension (d := 3) φ onto (dimension_of_projective_chart j i dim)
  have one : Q.height + 1 ≤ P.height := Ideal.height_add_one_le_of_lt_of_isPrime lt
  have two : Q.height + 1 + 1 ≤ R.height :=
    (add_le_add one le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)
  apply (ENat.add_le_add_iff_right (by simp : (5 : ℕ∞) ≠ ⊤)).mp
  calc
    Q.height + 5 = Q.height + 1 + 1 + 3 := by rw [add_assoc,add_assoc] <;> rfl
    _ ≤ R.height + 3 := add_le_add two le_rfl
    _ = ((n+7 : ℕ) : ℕ∞) := chart
    _ = ((n+2 : ℕ) : ℕ∞) + 5 := by exact_mod_cast (show n + 7 = n + 2 + 5 from rfl)

variable [IsAlgClosed k] [CharZero k] (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3)

/-- The generic image prime is a minimal prime of the ideal generated
by any count n independent quadrics through the complete embedding. -/
theorem component_of_quadrics [IsIntegral Y] {d : ℤ} (v : AtVolume s dim d)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j)
    (F : Fin (count n) → polyGrading k (n+6) 2) (ind : LinearIndependent k F)
    (each : ∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) :
    (j (genericPoint Y)).asHomogeneousIdeal.toIdeal ∈
      (Ideal.span (Set.range (fun i => (F i).val))).minimalPrimes := by
  let η := j (genericPoint Y)
  let P := η.asHomogeneousIdeal.toIdeal
  refine ⟨⟨η.isPrime,Ideal.span_le.mpr ?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact mem_imagePrime_of_equation j 2 (F i) (each i) (genericPoint Y)
  · intro Q hQ le
    by_contra nle
    let H := Q.homogeneousCore (polyGrading k (n+6))
    letI : H.toIdeal.IsPrime := hQ.1.homogeneousCore
    have lt : H.toIdeal < P :=
      lt_of_le_of_lt (Ideal.toIdeal_homogeneousCore_le _ _) (lt_of_le_not_ge le nle)
    have ht := proper_subprime_height j dim comp.2.2.1 H.toIdeal lt
    have low (a) (ha : a ∈ H.toIdeal) := lowDegree_zero_of_mem_genericPrime j comp.2.2.1 a (lt.le ha)
    have mem (i : Fin (count n)) : (F i).val ∈ H.toIdeal :=
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨2,(F i).property⟩
        (hQ.2 (Ideal.subset_span (Set.mem_range_self i)))
    obtain ⟨G,nz,van,split⟩ := cone_estimate k (n+1) n (Nat.le_succ n) H.toIdeal
      H.isHomogeneous ht low F ind mem
    exact no_lowRank_at_generic s dim v j comp ⟨G,nz,lt.le van,split⟩

/-- An explicit dense open in the embedded threefold separates its
component from every other component of the chosen quadratic locus. -/
theorem quadratic_component [IsIntegral Y] (v : AtVolume s dim (2 * (n : ℤ) + 8))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) :
    ∃ F : Fin (count n) → polyGrading k (n+6) 2, LinearIndependent k F ∧
      (∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) ∧
      ∃ U : Y.Opens, genericPoint Y ∈ U ∧ ∀ y ∈ U,
        ∀ Q : Ideal (MvPolynomial (Fin (n+7)) k), Q.IsPrime → (∀ i, (F i).val ∈ Q) →
          Q ≤ (j y).asHomogeneousIdeal.toIdeal →
          (j (genericPoint Y)).asHomogeneousIdeal.toIdeal ≤ Q := by
  obtain ⟨F,ind,each⟩ := image_quadrics s dim v j comp
  obtain ⟨W,hη,only⟩ := isolate_component _ _ (component_of_quadrics s dim v j comp F ind each)
  refine ⟨F,ind,each,j ⁻¹ᵁ W,hη,?_⟩
  intro y hy Q prime rel le
  exact only (j y) hy Q prime (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact rel i)) le

end FanoThreefolds.PanelE.GenusBound.Projection
