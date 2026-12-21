import FanoThreefolds.NativeGenusBoundAffineJets
import FanoThreefolds.NativeGenusBoundProjectionCore
import FanoThreefolds.LowGenusHomogeneousRelation

open MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (substitution)
open FanoThreefolds.PanelE.QuadricNet
  (translatedDehom_independent translatedDehom_degree translate_dehom_centered_substitution)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Projection
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]

section Chart

variable {m : ℕ} (τ : MvPolynomial (Fin (m+1)) k →+* A) (j : Fin (m+1))
  (scalar : ∀ b : k, τ (C b) = algebraMap k A b) (unit : τ (X j) = 1)
  (c : Fin m → k)

def coords (i : Fin m) : A := τ (X (j.succAbove i)) - algebraMap k A (c i)

include scalar unit in
theorem evaluate_chart (a : MvPolynomial (Fin (m+1)) k) :
    aeval (coords τ j c) (QuadricNet.translate c (dehomCoeff k j a)) = τ a := by
  let e : MvPolynomial (Fin m) k →ₐ[k] A := aeval (coords τ j c)
  have h : e.toRingHom.comp ((QuadricNet.translate c).toRingHom.comp (dehomCoeff k j)) = τ := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change aeval (coords τ j c) (QuadricNet.translate c (dehomCoeff k j (C b))) = τ (C b)
      rw [dehomCoeff_eq_aeval,aeval_C,MvPolynomial.algebraMap_eq,
        QuadricNet.translate,aeval_C,MvPolynomial.algebraMap_eq,aeval_C,scalar]
    · intro i
      change aeval (coords τ j c) (QuadricNet.translate c (dehomCoeff k j (X i))) = τ (X i)
      rcases Fin.eq_self_or_eq_succAbove j i with eq | ⟨l,rfl⟩
      · subst i
        rw [dehomCoeff_X_self,map_one,map_one,unit]
      · rw [dehomCoeff_X_succAbove,QuadricNet.translate,aeval_X,map_add,aeval_X,aeval_C]
        exact sub_add_cancel _ _
  exact DFunLike.congr_fun h a

include scalar unit in
theorem generate_chart (onto : Function.Surjective τ) :
    Algebra.adjoin k (Set.range (coords τ j c)) = ⊤ := by
  have surj : Function.Surjective (aeval (coords τ j c) : MvPolynomial (Fin m) k →ₐ[k] A) := by
    intro b
    obtain ⟨a,rfl⟩ := onto b
    exact ⟨_,evaluate_chart τ j scalar unit c a⟩
  exact (MvPolynomial.aeval_range _).symm.trans ((AlgHom.range_eq_top _).mpr surj)

end Chart

private theorem homogeneous_linear {ι : Type*} (a : MvPolynomial ι k)
    (deg : a.totalDegree ≤ 1) (zero : a.coeff 0 = 0) : a.IsHomogeneous 1 := by
  intro b hb
  change Finsupp.weight (fun _ : ι => (1 : ℕ)) b = 1
  rw [← Finsupp.degree_eq_weight_one]
  have bound : b.degree ≤ 1 := (le_totalDegree (mem_support_iff.mpr hb)).trans deg
  have nonzero : b.degree ≠ 0 := by
    intro h
    have hb0 := (Finsupp.degree_eq_zero_iff b).mp h
    rw [hb0] at hb
    exact hb zero
  omega

section Lift

variable {n : ℕ} (τ : MvPolynomial (Fin (n+2)) k →+* A) (j : Fin (n+2))
  (scalar : ∀ b : k, τ (C b) = algebraMap k A b) (unit : τ (X j) = 1)
  (c : Fin (n+1) → k)

include scalar unit in
theorem lift_eval (a : MvPolynomial (Fin (n+1)) k) :
    τ (substitution (centeredHyperplane j c) a) = aeval (coords τ j c) a := by
  rw [← evaluate_chart τ j scalar unit c,translate_dehom_centered_substitution]

include scalar unit in
theorem chart_no_linear
    (low : ∀ v : polyGrading k (n+1) 1, τ v.val = 0 → v = 0)
    (atZero : ∀ a ∈ RingHom.ker (aeval (coords τ j c) :
      MvPolynomial (Fin (n+1)) k →ₐ[k] A), a.coeff 0 = 0)
    (a : MvPolynomial (Fin (n+1)) k)
    (van : a ∈ RingHom.ker (aeval (coords τ j c) : MvPolynomial (Fin (n+1)) k →ₐ[k] A))
    (deg : a.totalDegree ≤ 1) : a = 0 := by
  let σ := substitution (centeredHyperplane j c)
  let v : polyGrading k (n+1) 1 := ⟨σ a,σ.map_mem (homogeneous_linear a deg (atZero a van))⟩
  have vl : τ v.val = 0 := (lift_eval τ j scalar unit c a).trans (RingHom.mem_ker.mp van)
  have zero : σ a = 0 := congrArg Subtype.val (low v vl)
  have eq : QuadricNet.translate c (dehomCoeff k j (σ a)) = a := translate_dehom_centered_substitution j c a
  simpa only [zero,map_zero] using eq.symm

include scalar unit in
theorem lift_lowRank
    (h : LowRank n (RingHom.ker (aeval (coords τ j c) : MvPolynomial (Fin (n+1)) k →ₐ[k] A))) :
    LowRank (n+1) (RingHom.ker τ) := by
  obtain ⟨Q,nz,van,l,eq⟩ := h
  let σ := substitution (centeredHyperplane j c)
  let F : polyGrading k (n+1) 2 := ⟨σ Q.val,σ.map_mem Q.property⟩
  let b (a : Fin 4) : polyGrading k (n+1) 1 := ⟨σ (l a).val,σ.map_mem (l a).property⟩
  have inv : QuadricNet.translate c (dehomCoeff k j F.val) = Q.val :=
    translate_dehom_centered_substitution j c Q.val
  refine ⟨F,?_,?_,b,?_⟩
  · intro zero
    apply nz
    apply Subtype.ext
    simpa only [Submodule.coe_zero,zero,map_zero] using inv.symm
  · exact RingHom.mem_ker.mpr ((lift_eval τ j scalar unit c Q.val).trans (RingHom.mem_ker.mp van))
  · change σ Q.val = σ (l 0).val * σ (l 1).val + σ (l 2).val * σ (l 3).val
    rw [eq,map_add,map_mul,map_mul]

end Lift

set_option maxHeartbeats 550000 in
/-- Projection from a smooth rational chart point. The same argument works for a
normalized cone prime and for the coordinate ring of a scheme-theoretic image. -/
theorem project_chart_at [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.FiniteType k A]
    {ambient n : ℕ} (ih : ConeEstimate k ambient n) (τ : MvPolynomial (Fin (ambient+7)) k →+* A)
    (j : Fin (ambient+7)) (scalar : ∀ b : k, τ (C b) = algebraMap k A b)
    (unit : τ (X j) = 1) (onto : Function.Surjective τ)
    (dim : ∀ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) → ambient + 3 ≤ n + d)
    (low : ∀ v : polyGrading k (ambient+6) 1, τ v.val = 0 → v = 0)
    (F : Fin (count (n+1)) → polyGrading k (ambient+6) 2)
    (ind : LinearIndependent k F) (each : ∀ i, τ (F i).val = 0) :
    LowRank (ambient+6) (RingHom.ker τ) := by
  classical
  obtain ⟨d,dimA,m,hm,⟨e⟩,jets⟩ := exists_smooth_point k A
  have dimLower := dim d dimA
  letI : m.IsMaximal := hm
  let ε : A →ₐ[k] k := e.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  have em : RingHom.ker ε = m := by
    ext a
    change e (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
    rw [← e.map_zero]
    exact e.injective.eq_iff.trans Ideal.Quotient.eq_zero_iff_mem
  let c (b : Fin (ambient+6)) := ε (τ (X (j.succAbove b)))
  let x := coords τ j c
  let φ : MvPolynomial (Fin (ambient+6)) k →ₐ[k] A := aeval x
  let p := RingHom.ker φ
  letI : p.IsPrime := RingHom.ker_isPrime φ
  have zero (b : Fin (ambient+6)) : ε (x b) = 0 := by
    change ε (τ (X (j.succAbove b)) - algebraMap k A (c b)) = 0
    rw [map_sub,ε.commutes,Algebra.algebraMap_self_apply]
    exact sub_self _
  obtain ⟨surj,center,atZero⟩ := centered_presentation_point x
    (generate_chart τ j scalar unit c onto) ε zero
  rw [em] at center
  let r := Module.finrank k ((p.restrictScalars k).map (homogeneousComponent 1))
  have rank : r + d = ambient + 6 :=
    chart_linear_part_rank φ surj m center atZero (Localization.AtPrime m) jets
  have hgt : p.height + (d : ℕ∞) = ((ambient+6 : ℕ) : ℕ∞) :=
    chart_height_add_dimension φ surj dimA
  have cap : p.height ≤ (r : ℕ∞) := by
    apply (ENat.add_le_add_iff_right (by simp : (d : ℕ∞) ≠ ⊤)).mp
    rw [hgt,← Nat.cast_add,rank]
  let polys (i : Fin (count (n+1))) := QuadricNet.translate c (dehomCoeff k j (F i).val)
  have rel (i : Fin (count (n+1))) : polys i ∈ p :=
    RingHom.mem_ker.mpr ((evaluate_chart τ j scalar unit c (F i).val).trans (each i))
  have indep : LinearIndependent k polys := translatedDehom_independent j c 2 F ind
  have rpos : 0 < r := by
    by_contra! h
    have eq : p = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp
      (le_antisymm (by simpa only [show r = 0 by omega,Nat.cast_zero] using cap) bot_le)
    let i : Fin (count (n+1)) := ⟨0,count_pos _⟩
    exact indep.ne_zero i (show polys i ∈ (⊥ : Ideal (MvPolynomial (Fin (ambient+6)) k)) from eq ▸ rel i)
  have rcap : r ≤ n + 3 := by omega
  have bound : p.height ≤ ((n+3 : ℕ) : ℕ∞) := cap.trans (by exact_mod_cast rcap)
  apply lift_lowRank τ j scalar unit c
  exact centered_step_at ih p bound (chart_no_linear τ j scalar unit c low atZero)
    atZero rpos rcap polys indep rel (fun i => translatedDehom_degree j c 2 (F i))

theorem project_chart [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.FiniteType k A]
    {n : ℕ} (ih : ConeBound k n) (τ : MvPolynomial (Fin (n+7)) k →+* A)
    (j : Fin (n+7)) (scalar : ∀ b : k, τ (C b) = algebraMap k A b)
    (unit : τ (X j) = 1) (onto : Function.Surjective τ)
    (dim : ∀ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) → 3 ≤ d)
    (low : ∀ v : polyGrading k (n+6) 1, τ v.val = 0 → v = 0)
    (F : Fin (count (n+1)) → polyGrading k (n+6) 2)
    (ind : LinearIndependent k F) (each : ∀ i, τ (F i).val = 0) :
    LowRank (n+6) (RingHom.ker τ) := by
  refine project_chart_at ih τ j scalar unit onto ?_ low F ind each
  intro d hd
  exact Nat.add_le_add_left (dim d hd) n

end
end FanoThreefolds.PanelE.GenusBound.Projection
