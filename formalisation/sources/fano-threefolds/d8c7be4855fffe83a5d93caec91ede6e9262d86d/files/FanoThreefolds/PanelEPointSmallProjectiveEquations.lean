import FanoThreefolds.PanelEPointSmallCoefficientField
import StacksFrontier.AlgebraicGeometry.ProjQuotientFiniteCover.Basic
import Mathlib.Data.Fintype.EquivFin

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.IdealOfClosedSubscheme
open Stacks.ClosedSubschemeProjQuotient
open Stacks.ProjQuotientFiniteCover

namespace FanoThreefolds.PanelE

universe u
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Finite homogeneous equations over an actual universe-zero field for the full
homogeneous ideal of a given projective embedding. The displayed isomorphism and
its triangle keep the original embedded scheme; marked coordinates descend too. -/
theorem pointBase_smallProjectiveEquations
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (N+1)) k))
    [IsClosedImmersion j] (x : Fin (N+1) → k) :
    let Γ := MvPolynomial.homogeneousSubmodule (Fin (N+1)) k
    ∃ (e : X ≅ projQuotient Γ j), e.hom ≫ ambientHom Γ j = j ∧
      ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : IsAlgClosed E) (_ : Countable E)
        (i : E →+* k) (_ : E →+* ℂ) (m : ℕ) (d : Fin m → ℕ)
        (F : Fin m → MvPolynomial (Fin (N+1)) E) (x₀ : Fin (N+1) → E),
        (∀ l, (F l).IsHomogeneous (d l)) ∧
        idealOfClosedSubscheme Γ j = Ideal.span (Set.range (fun l => MvPolynomial.map i (F l))) ∧
        ∀ l, i (x₀ l) = x l := by
  classical
  let P := MvPolynomial (Fin (N+1)) k
  let Γ := MvPolynomial.homogeneousSubmodule (Fin (N+1)) k
  let I := idealOfClosedSubscheme Γ j
  refine ⟨Stacks.ProjQuotientFiniteCover.projectiveSpace_projQuotientIso k (N+1) j,
    Stacks.ProjQuotientFiniteCover.projectiveSpace_projQuotientIso_hom_comp_ambientHom k (N+1) j, ?_⟩
  have hom : I.IsHomogeneous Γ := idealOfClosedSubscheme_isHomogeneous Γ j
  obtain ⟨S, hs⟩ := (Ideal.IsHomogeneous.iff_exists Γ I).mp hom
  let T : Set P := Subtype.val '' S
  have hT : I = Ideal.span T := hs
  have finiteSpan : (Submodule.span P T).FG := IsNoetherian.noetherian _
  obtain ⟨t, sub, same⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).1 finiteSpan
  let f : Fin t.card → P := fun l => (t.equivFin.symm l).val
  have enum : Set.range f = (t : Set P) := by
    ext a
    constructor
    · rintro ⟨l,rfl⟩
      exact (t.equivFin.symm l).property
    · intro ha
      refine ⟨t.equivFin ⟨a,ha⟩, ?_⟩
      simp only [f, Equiv.symm_apply_apply]
  have degree (l : Fin t.card) : ∃ d, (f l).IsHomogeneous d := by
    obtain ⟨s, _, h⟩ := sub (t.equivFin.symm l).property
    rw [show f l = (s : P) from h.symm]
    exact s.property
  choose d hd using degree
  obtain ⟨E, eField, eChar, eClosed, eCount, i, c, F, x₀, hF, hx⟩ :=
    pointBase_exists_small_field_of_equations f x
  refine ⟨E, eField, eChar, eClosed, eCount, i, c, t.card, d, F, x₀, ?_, ?_, hx⟩
  · intro l
    apply (pointBase_map_homogeneous_iff i (F l) (d l)).1
    rw [hF]
    exact hd l
  · change I = _
    simp_rw [hF]
    rw [enum]
    exact hT.trans same

end FanoThreefolds.PanelE
