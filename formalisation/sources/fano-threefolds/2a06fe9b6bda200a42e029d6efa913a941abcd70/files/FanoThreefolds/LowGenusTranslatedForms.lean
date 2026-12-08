import FanoThreefolds.PanelEMarkedProjection
import FanoThreefolds.LowGenusFormRestriction

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.QuadricNet

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def translate {k : Type u} [Field k] {n : ℕ} (c : Fin n → k) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval (fun i => X i + C (c i))

theorem translate_injective {k : Type u} [Field k] {n : ℕ} (c : Fin n → k) :
    Function.Injective (translate c) := by
  have inv : (translate (-c)).comp (translate c) = AlgHom.id k _ := by
    ext i
    simp [translate,algebraMap_eq]
  intro a b eq
  exact (show (translate (-c)).comp (translate c) a = (translate (-c)).comp (translate c) b
    from congrArg (translate (-c)) eq) |> fun h => by simpa only [inv,AlgHom.id_apply] using h

noncomputable def dehomLinear {k : Type u} [Field k] {n : ℕ} (j : Fin (n+1)) (d : ℕ) :
    polyGrading k n d →ₗ[k] MvPolynomial (Fin n) k :=
  (aeval (fun a => (finSuccEquiv' j a).elim 1 MvPolynomial.X) :
    MvPolynomial (Fin (n+1)) k →ₐ[k] MvPolynomial (Fin n) k).toLinearMap.comp
      (polyGrading k n d).subtype

theorem dehomLinear_apply {k : Type u} [Field k] {n : ℕ} (j : Fin (n+1))
    (d : ℕ) (F : polyGrading k n d) : dehomLinear j d F = dehomCoeff k j F.val :=
  (dehomCoeff_eq_aeval k j F.val).symm

theorem dehomLinear_injective {k : Type u} [Field k] {n : ℕ} (j : Fin (n+1)) (d : ℕ) :
    Function.Injective (dehomLinear (k := k) j d) := by
  intro F G h
  rw [dehomLinear_apply,dehomLinear_apply] at h
  let gr := polyGrading k n
  let x := X (R := k) j
  have frac := congrArg (chartRingEquiv k j) h
  rw [chartRingEquiv_dehomCoeff k j d F.val (by simpa using F.property),
    chartRingEquiv_dehomCoeff k j d G.val (by simpa using G.property)] at frac
  let den : Submonoid.powers x := ⟨x ^ d, ⟨d, rfl⟩⟩
  have loc : Localization.mk F.val den = Localization.mk G.val den :=
    congrArg (fun z : HomogeneousLocalization.Away gr x => z.val) frac
  obtain ⟨c,eq⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp loc)
  change c.val * (x ^ d * F.val) = c.val * (x ^ d * G.val) at eq
  have xn : x ≠ 0 := X_ne_zero j
  have cn : c.val ≠ 0 := by
    obtain ⟨a,ha⟩ := c.property
    rw [← ha]
    exact pow_ne_zero _ xn
  exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero d xn) (mul_left_cancel₀ cn eq))

theorem translatedDehom_independent {k : Type u} [Field k] {n r : ℕ}
    (j : Fin (n+1)) (c : Fin n → k) (d : ℕ) (F : Fin r → polyGrading k n d)
    (h : LinearIndependent k F) :
    LinearIndependent k (fun i => translate c (dehomCoeff k j (F i).val)) := by
  let f := (translate c).toLinearMap.comp (dehomLinear j d)
  have inj : Function.Injective f := (translate_injective c).comp (dehomLinear_injective j d)
  have indep := h.map' f (LinearMap.ker_eq_bot.mpr inj)
  simpa only [f,Function.comp_def,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    dehomLinear_apply] using indep

theorem translatedDehom_degree {k : Type u} [Field k] {n : ℕ} (j : Fin (n+1))
    (c : Fin n → k) (d : ℕ) (F : polyGrading k n d) :
    (translate c (dehomCoeff k j F.val)).totalDegree ≤ d := by
  apply (totalDegree_aeval_le _ (fun a => (totalDegree_add (X a) (C (c a))).trans (by simp))
    (dehomCoeff k j F.val)).trans
  exact (totalDegree_dehomCoeff_le k j F.val).trans F.property.totalDegree_le

end FanoThreefolds.PanelE.QuadricNet
