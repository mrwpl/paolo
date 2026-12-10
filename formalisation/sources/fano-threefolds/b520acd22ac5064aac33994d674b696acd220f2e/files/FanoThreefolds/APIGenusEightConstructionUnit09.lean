import FanoThreefolds.APIGenusEightConstructionUnit08
import FanoThreefolds.PanelBAmbientAlgebra

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

def pivot (k : Type u) [Field k] : polyGrading k 14 1 := ⟨X 0, isHomogeneous_X k 0⟩
abbrev boundaryForms (k : Type u) [Field k] : Unit → polyGrading k 14 1 := fun _ => pivot k
abbrev boundary (k : Type u) [Field k] := cutIdeal (boundaryForms k)

theorem raw_boundary_eq (k : Type u) [Field k] : boundary k = rawGrass k ⊔ rawFormIdeal k 1 (pivot k) := by simp [boundary,cutIdeal,boundaryForms]

def boundaryPoly (k : Type u) [Field k] (t : Fin 15) := matrixMinors (universal k t) 0

private theorem pivot_pattern : ∀ t : Fin 15, t ≠ 0 →
    (plus t 0 = 0 ∧ ∀ j, plus t j ≠ 1) ∨ (plus t 0 = 1 ∧ ∀ j, plus t j ≠ 0) ∨
      ((∀ j, plus t j ≠ 0) ∧ ∀ j, plus t j ≠ 1) := by decide

private def chartVar (t : Fin 15) (c : Fin 6) (h : c ∉ Set.range (plus t)) (i : Fin 2) : Vars.{u} t := ⟨⟨c,h⟩,i⟩

/-- On charts meeting p01=0 the equation is a signed free variable or a generic minor. -/
theorem prime_boundaryPoly (k : Type u) [Field k] (t : Fin 15) (ht : t ≠ 0) : Prime (boundaryPoly k t) := by
  let M := universal k t
  have piv {c : Fin 6} (hc : plus t 0 = c) (i : Fin 2) : M i c = if i = 0 then 1 else 0 := by
    rw [← hc]; exact Grassmannian.chartMatrix_apply_self (k := 4) (n := 6) (plus t)
      (X : Vars.{u} t → MvPolynomial (Vars.{u} t) k) i 0
  have p0 {c : Fin 6} (hc : plus t 0 = c) : M 0 c = 1 := (piv hc 0).trans (if_pos rfl)
  have p1 {c : Fin 6} (hc : plus t 0 = c) : M 1 c = 0 := (piv hc 1).trans (if_neg (by decide : (1 : Fin 2) ≠ 0))
  have free (c : Fin 6) (h : c ∉ Set.range (plus t)) (i : Fin 2) : M i c = X (chartVar.{u} t c h i) :=
    Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 6) (plus t) (X : Vars.{u} t → MvPolynomial (Vars.{u} t) k) i h
  have nr {c : Fin 6} (h : ∀ j, plus t j ≠ c) : c ∉ Set.range (plus t) := by rintro ⟨j,hj⟩; exact h j hj
  rw [boundaryPoly, minor_plus]; change Prime (M 0 0 * M 1 1 - M 0 1 * M 1 0)
  rcases pivot_pattern t ht with ⟨h0,h1⟩ | ⟨h1,h0⟩ | ⟨h0,h1⟩
  · rw [p0 h0,p1 h0,free 1 (nr h1) 1,one_mul,mul_zero,sub_zero]; exact MvPolynomial.X_prime
  · rw [p0 h1,p1 h1,free 0 (nr h0) 1,mul_zero,one_mul,zero_sub]; exact MvPolynomial.X_prime.neg
  · let a := chartVar.{u} t 0 (nr h0)
    let b := chartVar.{u} t 1 (nr h1)
    simp only [free 0 (nr h0),free 1 (nr h1)]
    change Prime (X (a 0) * X (b 1) - X (b 0) * X (a 1) : MvPolynomial (Vars.{u} t) k)
    apply Irreducible.prime; apply FanoThreefolds.PanelB.irreducible_generic_minor
    · exact fun e => (show (1 : Fin 2) ≠ 0 by decide) (congrArg (fun v : Vars.{u} t => v.down.2) e)
    · exact fun e => (show (1 : Fin 2) ≠ 0 by decide) (congrArg (fun v : Vars.{u} t => v.down.2) e)
    · exact fun e => (show (1 : Fin 6) ≠ 0 by decide) (congrArg (fun v : Vars.{u} t => v.down.1.val) e)
    · exact fun e => (show (0 : Fin 6) ≠ 1 by decide) (congrArg (fun v : Vars.{u} t => v.down.1.val) e)
    · exact fun e => (show (0 : Fin 2) ≠ 1 by decide) (congrArg (fun v : Vars.{u} t => v.down.2) e)

abbrev boundaryChartIdeal (k : Type u) [Field k] (t : Fin 15) := Ideal.span (Set.range fun i : Unit => minorSubst k t (dehomCoeff k t ((boundaryForms k) i).val))

theorem boundaryChartPrime (k : Type u) [Field k] (t : Fin 15) (ht : t ≠ 0) : (boundaryChartIdeal k t).IsPrime := by
  change (Ideal.span (Set.range fun _ : Unit => minorSubst k t (dehomCoeff k t (X 0)))).IsPrime
  rw [Set.range_const,subst_dehom_X k t 0]
  exact (Ideal.span_singleton_prime (prime_boundaryPoly k t ht).ne_zero).mpr (prime_boundaryPoly k t ht)

theorem boundary_chart_isDomain (k : Type u) [Field k] (t : Fin 15) (ht : t ≠ 0) : IsDomain Γ((boundary k).subscheme,subschemeChart (boundary k).subschemeι t) := by
  letI := boundaryChartPrime k t ht
  let e : (MvPolynomial (Vars.{u} t) k ⧸ boundaryChartIdeal k t) ≃+* Γ((boundary k).subscheme,subschemeChart (boundary k).subschemeι t) := cutChartEquiv (boundary k).subschemeι (boundaryForms k) (Scheme.IdealSheafData.ker_subschemeι _) t
  exact e.symm.toMulEquiv.isDomain _

theorem boundary_chart_isIntegral (k : Type u) [Field k] (t : Fin 15) (ht : t ≠ 0) : IsIntegral (subschemeChart (boundary k).subschemeι t).toScheme := by
  letI := boundary_chart_isDomain k t ht
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (boundary k).subschemeι t).isoSpec.inv

theorem ambient_chart_isIntegral (k : Type u) [Field k] (t : Fin 15) : IsIntegral (subschemeChart (rawGrass k).subschemeι t).toScheme := by
  letI : IsDomain Γ((rawGrass k).subscheme,subschemeChart (rawGrass k).subschemeι t) := (ambientChartEquiv k t).symm.toMulEquiv.isDomain _
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (rawGrass k).subschemeι t).isoSpec.inv

end
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
