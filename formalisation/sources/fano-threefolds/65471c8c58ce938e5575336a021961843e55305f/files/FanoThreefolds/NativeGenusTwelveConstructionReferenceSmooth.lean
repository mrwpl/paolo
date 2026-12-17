import FanoThreefolds.NativeGenusTwelveConstructionReferenceEquivalences
import FanoThreefolds.NativeGenusTwelveConstructionReferenceOpen

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight

universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable (k : Type u) [Field k]

private theorem deriv_two (i : Vars.{u} 4) : pderiv i (2 : QPoly k) = 0 := by
  rw [← one_add_one_eq_two,map_add,pderiv_one,zero_add]

/-- The coefficient of d in the equation is -2w³. -/
theorem q_deriv_d :
    pderiv (ULift.up (3 : Fin 4)) (qEquation k 0) = -2 * qVar k 2 ^ 3 := by
  simp [qEquation,relation,qVar,pderiv_mul,pderiv_pow,pderiv_one,deriv_two,Pi.single_apply]
  <;> ring

theorem q_deriv_u :
    pderiv (ULift.up (0 : Fin 4)) (qEquation k 0) =
      1 + 2 * qVar k 2 * (qVar k 1 - 2 * qVar k 2 * qVar k 0) := by
  simp [qEquation,relation,qVar,pderiv_mul,pderiv_pow,pderiv_one,deriv_two,Pi.single_apply]
  <;> ring <;> exact Or.inl trivial

theorem q_full [CharZero k] : Jets.Full (qEquation k) := by
  intro x _
  let w := x (ULift.up (2 : Fin 4))
  have enough (i : Fin 4) (nz : eval x (pderiv (ULift.up i) (qEquation k 0)) ≠ 0) :
      ∃ e : Fin 1 ↪ Vars.{u} 4,
        (Matrix.of fun a b : Fin 1 => eval x (pderiv (e a) (qEquation k b))).det ≠ 0 := by
    refine ⟨⟨fun _ => ULift.up i,fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩
    rw [Matrix.det_fin_one]
    exact nz
  by_cases hw : w = 0
  · apply enough 0
    rw [q_deriv_u]
    simp [qVar, show x (ULift.up (2 : Fin 4)) = 0 from hw]
  · apply enough 3
    rw [q_deriv_d,map_mul,map_neg,map_ofNat,map_pow,qVar,eval_X]
    exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero _ hw)

abbrev SmoothThree {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3) f

private theorem transport {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : A →+* C} (e : B ≃+* C)
    (he : e.toRingHom.comp f = g) (smooth : SmoothThree g) : SmoothThree f := by
  have iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have h := iso.1 _ e.symm smooth
  rw [← he,← RingHom.comp_assoc,
    show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from RingHom.ext e.symm_apply_apply,
    RingHom.id_comp] at h
  exact h

theorem p_smooth : SmoothThree (coefficient k p) := by
  obtain ⟨e,he,_⟩ := p_equiv k
  apply transport e he
  change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3) (algebraMap k (PRing k))
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have card : Nat.card (Vars.{u} 3) = 3 := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 3)
  have h := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k (Vars.{u} 3)
  rw [card] at h
  exact h

theorem q_smooth [IsAlgClosed k] [CharZero k] : SmoothThree (coefficient k q) := by
  obtain ⟨e,he,_⟩ := q_equiv k
  apply transport e he
  have card : Nat.card (Vars.{u} 4) = 4 := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 4)
  have h := Jets.local_of_full (qEquation k) (q_full k)
  rw [card] at h
  exact h

theorem frame_smooth [IsAlgClosed k] [CharZero k] (i : Fin 4) :
    SmoothThree (coefficient k (pivot i)) := by
  fin_cases i
  · exact p_smooth k
  · exact q_smooth k
  · obtain ⟨e,he,_⟩ := opposite_equiv k opposite_qr
    exact transport e he (q_smooth k)
  · obtain ⟨e,he,_⟩ := opposite_equiv k opposite_ps
    exact transport e he (p_smooth k)

abbrev structureMap := inclusion k ≫ projToSpecCoeff k orderedDimension

/-- Smoothness of the actual reference member over its original field. -/
theorem smooth_three [IsAlgClosed k] [CharZero k] : SmoothOfRelativeDimension 3 (structureMap k) := by
  let j := inclusion k
  have h : j.ker = familyIdeal (net k) := Scheme.IdealSheafData.ker_subschemeι _
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension 3)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3))
    (fun i : Fin 4 => ⟨cell j (pivot i),isAffineOpen_subschemeChart j _⟩)
    (reference_cover j h.ge) fun i => ?_
  let c := pivot i
  let E := suppliedChart j (net k) h c
  let g := Jets.coeffEquiv k
  let f := ((structureMap k).appLE ⊤ (cell j c) le_top).hom
  have eq : f.comp g.toRingHom = E.toRingHom.comp (coefficient k c) :=
    suppliedChart_over j (net k) h c
  have iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have ht := iso.1 _ E (frame_smooth k i)
  rw [← eq] at ht
  have hs := iso.2 _ g.symm ht
  rwa [RingHom.comp_assoc,show g.toRingHom.comp g.symm.toRingHom = RingHom.id _ from
    RingHom.ext g.apply_symm_apply,RingHom.comp_id] at hs

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
