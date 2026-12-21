import FanoThreefolds.NativeGenusBoundChartPrime
import FanoThreefolds.NativeGenusBoundProjectionChart
import FanoThreefolds.LowGenusFiveImageCone
import FanoThreefolds.LowGenusImagePrimes

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelE.QuadricNet (equationIdeal_le_iff_chart)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Projection

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projection from a smooth point of a normalized chart of the integral cone.
Starting with a homogeneous prime, this needs no smoothness or dimension
hypothesis on any projected projective image beyond the stated height bound. -/
theorem cone_estimate (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (m n : ℕ)
    (le : n ≤ m) : ConeEstimate k m n := by
  classical
  induction n generalizing m with
  | zero => exact cone_base_at k m
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have prev := ih m (by omega)
    refine fun p _ hom cap low F ind each => ?_
    let j : Fin (m+7) := 0
    have nz : X j ∉ p := by
      intro mem
      exact X_ne_zero j (low _ mem (isHomogeneous_X k j).totalDegree_le)
    obtain ⟨r,minimal,keep⟩ := prime_chart (polyGrading k (m+6)) p hom (X j)
      (isHomogeneous_X k j) nz
    let S := MvPolynomial (Fin (m+7)) k
    letI : r.IsPrime := minimal.isPrime
    let π := Ideal.Quotient.mk r
    have scalar (t : k) : π (C t) = algebraMap k (S ⧸ r) t := rfl
    have unit : π (X j) = 1 := by
      have mem : X j - 1 ∈ r := (le_sup_right.trans minimal.le)
        (Ideal.mem_span_singleton_self (X j - 1))
      exact (sub_eq_zero.mp ((map_sub π (X j) 1).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr mem))).trans (map_one π)
    have dim (d : ℕ) (dimA : ringKrullDim (S ⧸ r) = (d : WithBot ℕ∞)) : m + 3 ≤ n + d := by
      have h := chart_dimension_lower (m := m+7) (c := n+3) p r minimal cap dimA
      omega
    have nd (v : polyGrading k (m+6) 1) (zero : π v.val = 0) : v = 0 := by
      have inside := (keep 1 v.val v.property).mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
      exact Subtype.ext (low _ inside v.property.totalDegree_le)
    have vanish (i : Fin (count (n+1))) : π (F i).val = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((keep 2 _ (F i).property).mpr (each i))
    obtain ⟨Q,nonzero,rel,l,pair⟩ := project_chart_at prev π j scalar unit
      Ideal.Quotient.mk_surjective dim nd F ind vanish
    have qr : Q.val ∈ r := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp rel)
    exact ⟨Q,nonzero,(keep 2 _ Q.property).mp qr,l,pair⟩

theorem cone_bound (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) :
    ConeBound k n := cone_estimate k n n le_rfl

theorem dehom_surjective (k : Type u) [Field k] {m : ℕ} (j : Fin (m+1)) :
    Function.Surjective (dehomCoeff k j) := by
  have e : (dehomCoeff k j).comp (rename (R := k) j.succAbove).toRingHom =
      RingHom.id (MvPolynomial (Fin m) k) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [dehomCoeff_eq_aeval]
    · change dehomCoeff k j (rename j.succAbove (X i)) = X i
      rw [rename_X,dehomCoeff_X_succAbove]
  exact fun a => ⟨rename j.succAbove a,DFunLike.congr_fun e a⟩

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

theorem dimension_of_projective_chart {m : ℕ} {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsIntegral Y] (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion i]
    (j : Fin (m+1)) [Nonempty (subschemeChart i j)] (dim : topologicalKrullDim Y = 3) :
    ringKrullDim Γ(Y,subschemeChart i j) = 3 := by
  let U := subschemeChart i j
  let aff := isAffineOpen_subschemeChart i j
  obtain ⟨y⟩ := ‹Nonempty (subschemeChart i j)›
  have dU := topologicalKrullDim_eq_of_isOpen k Y (i ≫ projToSpecCoeff k m)
    (U : Set Y) U.isOpen ⟨y.val,y.property⟩
  have dA : topologicalKrullDim (U : Set Y) = ringKrullDim Γ(Y,U) := by
    calc
      topologicalKrullDim (U : Set Y) = topologicalKrullDim (Spec Γ(Y,U)) :=
        IsHomeomorph.topologicalKrullDim_eq _ aff.isoSpec.hom.homeomorph.isHomeomorph
      _ = ringKrullDim Γ(Y,U) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  exact (dU.trans dA).symm.trans dim

theorem chart_scalar {k : Type u} [Field k] {m : ℕ} {Y : Scheme.{u}}
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (j : Fin (m+1)) (r : k) :
    chartPresentation i j (dehomCoeff k j (C r)) =
      (projectionChartCoefficients (i ≫ projToSpecCoeff k m) (subschemeChart i j)).hom r := by
  rw [dehomCoeff_eq_aeval,aeval_C,MvPolynomial.algebraMap_eq,chartPresentation_C]
  let p := i ≫ projToSpecCoeff k m
  let U := subschemeChart i j
  have tri : p.appTop ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op = p.appLE ⊤ U le_top := by
    rw [← appLE_top_top_eq_appTop p (by simp)]
    exact p.appLE_map _ _
  exact (ConcreteCategory.congr_hom tri ((Scheme.ΓSpecIso (.of k)).inv r)).symm

set_option maxHeartbeats 600000 in
/-- On a nondegenerate integral projective threefold the minimal-degree
count of quadratic equations forces a nonzero sum of two products over k.
The relation vanishes on the actual closed subscheme. -/
theorem image_lowRank {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {Y : Scheme.{u}} [IsIntegral Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion i]
    (dim : topologicalKrullDim Y = 3)
    (nd : Function.Injective (pullbackSectionTop i (twistingSheaf (polyGrading k (n+6)) 1)))
    (F : Fin (count (n+1)) → polyGrading k (n+6) 2) (ind : LinearIndependent k F)
    (eqs : ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker) :
    ∃ Q : polyGrading k (n+6) 2, Q.val ≠ 0 ∧ PanelG.RegularCut.equationIdeal Q ≤ i.ker ∧
      ∃ l : Fin 4 → polyGrading k (n+6) 1,
        Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val := by
  classical
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (i ≫ projToSpecCoeff k (n+6))
  let y := genericPoint Y
  have covered : y ∈ ⨆ j, subschemeChart i j := by rw [iSup_subschemeChart_eq_top]; trivial
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp covered
  letI : Nonempty (subschemeChart i j) := ⟨⟨y,hj⟩⟩
  let A : Type u := Γ(Y,subschemeChart i j)
  letI : Algebra k A :=
    (projectionChartCoefficients (i ≫ projToSpecCoeff k (n+6)) (subschemeChart i j)).hom.toAlgebra
  let τ : MvPolynomial (Fin (n+7)) k →+* A := (chartPresentation i j).comp (dehomCoeff k j)
  have scalar (r : k) : τ (C r) = algebraMap k A r := chart_scalar i j r
  have unit : τ (X j) = 1 :=
    (congrArg (chartPresentation i j) (dehomCoeff_X_self k j)).trans (map_one (chartPresentation i j))
  have onto : Function.Surjective τ :=
    (chartPresentation_surjective i j).comp (dehom_surjective k j)
  let ψ : MvPolynomial (Fin (n+7)) k →ₐ[k] A := { τ with commutes' := scalar }
  letI : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective ψ onto
  have lower (d : ℕ) (dimA : ringKrullDim A = (d : WithBot ℕ∞)) : 3 ≤ d := by
    have eq : (d : ℕ∞) = 3 := WithBot.coe_injective
      (dimA.symm.trans (dimension_of_projective_chart i j dim))
    exact (show d = 3 by exact_mod_cast eq).ge
  have linear (v : polyGrading k (n+6) 1) (hv : τ v.val = 0) : v = 0 := by
    have he := (equationIdeal_le_iff_chart i j v).mpr hv
    exact LowGenus.linear_zero_of_mem_genericPrime i nd v
      (LowGenus.mem_imagePrime_of_equation i 1 v he (genericPoint Y))
  have vanish (a : Fin (count (n+1))) : τ (F a).val = 0 :=
    (equationIdeal_le_iff_chart i j (F a)).mp (eqs a)
  obtain ⟨Q,nz,van,l,pair⟩ :=
    project_chart (cone_bound k n) τ j scalar unit onto lower linear F ind vanish
  exact ⟨Q,fun h => nz (Subtype.ext h),(equationIdeal_le_iff_chart i j Q).mpr
    (RingHom.mem_ker.mp van),l,pair⟩

end FanoThreefolds.PanelE.GenusBound.Projection
