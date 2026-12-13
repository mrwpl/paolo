import FanoThreefolds.APIGenusEightConstructionUnit07

/-! The pivot-chart substitution by minors, over an arbitrary coefficient ring. This is the
accepted field-level `Frame.minorSubst` calculation with the coefficient field replaced by a
commutative ring. -/

open AlgebraicGeometry MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame
universe u
namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable (A : Type u) [CommRing A]

def universal (t : Fin 15) : Matrix (Fin 2) (Fin 6) (MvPolynomial (Vars.{u} t) A) :=
  Grassmannian.chartMatrix (k := 4) (n := 6) (plus t) X

def minorSubst (t : Fin 15) : MvPolynomial (Fin 14) A →ₐ[A] MvPolynomial (Vars.{u} t) A :=
  aeval fun j => matrixMinors (universal A t) (t.succAbove j)

theorem subst_dehom (t : Fin 15) :
    (minorSubst A t).toRingHom.comp (dehomCoeff A t) = (aeval (matrixMinors (universal A t))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [RingHom.comp_apply, dehomCoeff_eq_aeval, minorSubst]
  · intro v
    by_cases ht : v = t
    · subst v; simp [dehomCoeff_X_self, matrixMinors, universal, Grassmannian.plucker_chartMatrix_self]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ht
      simp [dehomCoeff_X_succAbove, minorSubst]

theorem subst_dehom_X (t v : Fin 15) :
    minorSubst A t (dehomCoeff A t (X v)) = matrixMinors (universal A t) v := by
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] using
    DFunLike.congr_fun (subst_dehom A t) (X v)

theorem minorSubst_surjective (t : Fin 15) : Function.Surjective (minorSubst A t) := by
  classical
  have variable_preimage (a : Vars.{u} t) : ∃ b, minorSubst A t b = X a := by
    obtain ⟨⟨⟨j, hj⟩,i⟩⟩ := a
    let col := (plus t).setValue i j
    obtain ⟨v,hv⟩ := signedColumnEquiv.surjective col
    cases v with
    | inl v =>
      refine ⟨dehomCoeff A t (X v), (subst_dehom_X A t v).trans ?_⟩
      change Grassmannian.plucker (universal A t) (plus v) = _
      rw [show plus v = col from hv]
      exact Grassmannian.plucker_chartMatrix_setValue (k := 4) (n := 6) (plus t)
        (X : Vars.{u} t → MvPolynomial (Vars.{u} t) A) hj i
    | inr v =>
      refine ⟨-dehomCoeff A t (X v), ?_⟩
      rw [map_neg,subst_dehom_X,← minus_minor,show minus v = col from hv]
      exact Grassmannian.plucker_chartMatrix_setValue (k := 4) (n := 6) (plus t)
        (X : Vars.{u} t → MvPolynomial (Vars.{u} t) A) hj i
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, (minorSubst A t).commutes a⟩
  | add p q hp hq => obtain ⟨v,rfl⟩ := hp; obtain ⟨w,rfl⟩ := hq; exact ⟨v+w,map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨v,rfl⟩ := hp; obtain ⟨w,hw⟩ := variable_preimage i; exact ⟨v*w,by rw [map_mul,hw]⟩

theorem minorSubst_kernel_of_eval (t : Fin 15)
    (F : Fin 15 → MvPolynomial (Fin 15) A)
    (ev : ∀ {R : Type u} [CommRing R] (φ : MvPolynomial (Fin 15) A →+* R) (i : Fin 15),
      φ (F i) = fifteen (fun j => φ (X j)) i) :
    RingHom.ker (minorSubst A t).toRingHom = Ideal.span (Set.range fun i => dehomCoeff A t (F i)) := by
  let J := Ideal.span (Set.range fun i => dehomCoeff A t (F i))
  let Q := MvPolynomial (Fin 14) A ⧸ J
  let π := Ideal.Quotient.mk J
  let φ := π.comp (dehomCoeff A t)
  let p (v : Fin 15) := φ (X v)
  have ht : p t = 1 := by change π (dehomCoeff A t (X t)) = 1; rw [dehomCoeff_X_self, map_one]
  have hp (i : Fin 15) : fifteen p i = 0 := by
    change fifteen (fun j => φ (X j)) i = 0
    rw [← ev]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  let ρ : MvPolynomial (Vars.{u} t) A →+* Q := eval₂Hom (π.comp C) (pivotCoords p t)
  have mat : (universal A t).map ρ = normalizedMatrix p t := by
    have hv (a : Vars.{u} t) : ρ (X a) = pivotCoords p t a := eval₂Hom_X' _ _ _
    exact ((Grassmannian.chartMatrix_map (k := 4) (n := 6) (plus t) ρ (X (R := A))).symm).trans
      ((congrArg (Grassmannian.chartMatrix (k := 4) (n := 6) (plus t)) (funext hv)).trans
        (chartMatrix_recovered p t ht))
  have recovered (v : Fin 15) : ρ (matrixMinors (universal A t) v) = p v := by
    rw [matrixMinors, ← Grassmannian.plucker_map, mat]; exact congrFun (normalized_minors p t ht hp) v
  have comp : ρ.comp (minorSubst A t).toRingHom = π := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [minorSubst,ρ]
    · intro a; simp [minorSubst,recovered,p,φ,dehomCoeff_X_succAbove]
  apply le_antisymm
  · intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π a = 0
    rw [← comp,RingHom.comp_apply, RingHom.mem_ker.mp ha,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    change ((minorSubst A t).toRingHom.comp (dehomCoeff A t)) (F i) = 0
    rw [subst_dehom, ev]
    simpa using fifteen_on_minors (universal A t) i

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
