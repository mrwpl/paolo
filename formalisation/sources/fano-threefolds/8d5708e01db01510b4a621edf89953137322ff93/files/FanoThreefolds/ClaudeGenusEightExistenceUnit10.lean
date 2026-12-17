import FanoThreefolds.ClaudeGenusEightExistenceUnit09
import FanoThreefolds.APIGenusEightConstructionUnit31

/-! Algebra at the rational point: specializing the universal chart equations gives the
accepted field-level chart equations, and a Jacobian-regular specialization makes some Jacobian
minor a non-member of every prime over the specialization kernel. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (Vars)
universe u
namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem map_dehom {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (t : Fin 15)
    (P : MvPolynomial (Fin 15) A) :
    MvPolynomial.map φ (dehomCoeff A t P) = dehomCoeff B t (MvPolynomial.map φ P) := by
  have h : (MvPolynomial.map φ).comp (dehomCoeff A t) = (dehomCoeff B t).comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [dehomCoeff_eq_aeval]
    · intro v
      by_cases ht : v = t
      · subst v; simp [dehomCoeff_X_self]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
        simp [dehomCoeff_X_succAbove]
  exact DFunLike.congr_fun h P

theorem map_universal {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (t : Fin 15) :
    (universal A t).map (MvPolynomial.map φ) = universal B t :=
  (Grassmannian.chartMatrix_map (k := 4) (n := 6) (API20261208.GenusEight.Frame.plus t)
    (MvPolynomial.map φ) (X (R := A))).symm.trans
    (congrArg (Grassmannian.chartMatrix (k := 4) (n := 6) (API20261208.GenusEight.Frame.plus t))
      (funext fun a => map_X φ a))

theorem map_minorSubst {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (t : Fin 15)
    (P : MvPolynomial (Fin 14) A) :
    MvPolynomial.map φ (minorSubst A t P) = minorSubst B t (MvPolynomial.map φ P) := by
  have h : (MvPolynomial.map φ).comp (minorSubst A t).toRingHom =
      (minorSubst B t).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [minorSubst]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X]
      simp only [minorSubst, aeval_X]
      rw [API20261208.GenusEight.Frame.matrixMinors, ← Grassmannian.plucker_map, map_universal]
      rfl
  exact DFunLike.congr_fun h P

/-- Specializing the universal chart equations gives the accepted field-level equations. -/
theorem map_eqs (k : Type u) [Field k] (L₀ : Fin 5 → Lin k) (t : Fin 15) (i : Fin 5) :
    MvPolynomial.map (specialize k L₀) (eqs k t i) = API20261208.GenusEight.Frame.equation t (L₀ i) := by
  change MvPolynomial.map (specialize k L₀)
    (minorSubst (Coeff k) t (dehomCoeff (Coeff k) t (Ring.uLin k i).val)) = _
  rw [map_minorSubst, map_dehom, Ring.map_uLin]
  rfl

/-- Nullstellensatz: a Jacobian-regular system over an algebraically closed field has its
Jacobian minors generating the unit ideal of the quotient ring. -/
theorem span_jacobian_eq_top {k σ : Type u} [Field k] [IsAlgClosed k] [Finite σ] {m : ℕ}
    (f : Fin m → MvPolynomial σ k) (full : API20261208.GenusEight.Jets.Full f) :
    Ideal.span (Set.range (jacobian f)) = ⊤ := by
  classical
  let I := Ideal.span (Set.range f)
  by_contra h
  obtain ⟨q,hq,inc⟩ := Ideal.exists_le_maximal _ h
  letI : q.IsMaximal := hq
  let q' := Ideal.comap (Ideal.Quotient.mk I) q
  have hq' : q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x,heval⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hq'
  have point (p : MvPolynomial σ k) : Ideal.Quotient.mk I p ∈ q ↔ eval x p = 0 := by
    change p ∈ q' ↔ _; rw [heval,MvPolynomial.mem_vanishingIdeal_singleton_iff]; rfl
  obtain ⟨e,he⟩ := full x (fun i => (point _).1 (by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))]; exact q.zero_mem))
  have ht := inc (Ideal.subset_span (Set.mem_range_self e))
  have zero := (point _).1 ht
  rw [RingHom.map_det] at zero; exact he zero

/-- A prime over the specialization kernel avoids some Jacobian minor, as soon as the
specialized minors generate the unit ideal. -/
theorem exists_jacobian_notMem {A K σ : Type u} [CommRing A] [Field K] {m : ℕ}
    (φ : A →+* K) (hφ : Function.Surjective φ) (f : Fin m → MvPolynomial σ A)
    (q : Ideal (QRing f)) [q.IsPrime]
    (hq : ∀ a ∈ RingHom.ker φ, algebraMap A (QRing f) a ∈ q)
    (hspan : Ideal.span (Set.range (jacobian (fun i => MvPolynomial.map φ (f i)))) = ⊤) :
    ∃ e, jacobian f e ∉ q := by
  classical
  let f₀ := fun i => MvPolynomial.map φ (f i)
  let J := Ideal.span (Set.range f)
  let J₀ := Ideal.span (Set.range f₀)
  let μ : MvPolynomial σ A →+* MvPolynomial σ K := MvPolynomial.map φ
  have hμ : Function.Surjective μ := MvPolynomial.map_surjective φ hφ
  have hJ : J.map μ = J₀ := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hle : J ≤ RingHom.ker ((Ideal.Quotient.mk J₀).comp μ) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩))
  let ψ : QRing f →+* QRing f₀ := Ideal.Quotient.lift J ((Ideal.Quotient.mk J₀).comp μ)
    (fun a ha => hle ha)
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨Q, rfl⟩ := hμ P
    exact ⟨Ideal.Quotient.mk J Q, rfl⟩
  have hjac (e : Fin m ↪ σ) : ψ (jacobian f e) = jacobian f₀ e := by
    change Ideal.Quotient.mk J₀ (μ _) = Ideal.Quotient.mk J₀ _
    congr 1
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [μ, f₀, MvPolynomial.pderiv_map]
  have hker : RingHom.ker ψ ≤ q := by
    intro r hr
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h0 : μ P ∈ J₀ := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hr)
    have h1 : P ∈ J ⊔ RingHom.ker μ := by
      rw [← Ideal.comap_map_of_surjective' μ hμ J, hJ]; exact h0
    have h2 : J ⊔ RingHom.ker μ ≤ q.comap (Ideal.Quotient.mk J) := by
      apply sup_le
      · intro a ha
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact q.zero_mem
      · rw [MvPolynomial.ker_map, Ideal.map_le_iff_le_comap]
        intro a ha
        exact hq a ha
    exact h2 h1
  by_contra hno
  push Not at hno
  have hI : Ideal.span (Set.range (jacobian f)) ≤ q := by
    rw [Ideal.span_le]; rintro _ ⟨e, rfl⟩; exact hno e
  have top : Ideal.span (Set.range (jacobian f)) ⊔ RingHom.ker ψ = ⊤ := by
    rw [← Ideal.comap_map_of_surjective' ψ hψ, Ideal.map_span, ← Set.range_comp]
    have : ψ ∘ jacobian f = jacobian f₀ := funext hjac
    rw [this, hspan, Ideal.comap_top]
  exact (Ideal.IsPrime.ne_top ‹_›) (top_unique (top ▸ sup_le hI hker))

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
