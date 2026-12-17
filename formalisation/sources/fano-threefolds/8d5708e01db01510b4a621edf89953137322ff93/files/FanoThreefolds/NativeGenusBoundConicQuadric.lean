import FanoThreefolds.NativeGenusBoundConicRows

/-! At least one selected quadric cuts exactly the smooth conic in
the spanning plane, as an equality of ideal sheaves. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Projection
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsDomain R]
    {n : ℕ} (x y z : Fin (n+1) → k) (F : polyGrading k n 2)

theorem column_expansion (hit : aeval x F.val = 0) (A B D : R) :
    aeval (fun t => A * algebraMap k R (x t) +
      (B * algebraMap k R (y t) + D * algebraMap k R (z t))) F.val =
      A * (B * algebraMap k R (directional x y F.val) +
           D * algebraMap k R (directional x z F.val)) +
      (B^2 * algebraMap k R (aeval y F.val) +
       B*D * algebraMap k R (directional y z F.val) + D^2 * algebraMap k R (aeval z F.val)) := by
  have e := quadric_translate x F hit
    (fun t => B * algebraMap k R (y t) + D * algebraMap k R (z t)) A 1
  rw [polar_plane x y z B D F,quadric_on_line y z B D F.val F.property] at e
  simpa only [one_mul,mul_one,one_pow] using e

private theorem coefficients (a b c d e : k)
    (eq : Polynomial.X * Polynomial.C a + Polynomial.X^2 * Polynomial.C b +
      (Polynomial.X^2 * Polynomial.C c + Polynomial.X * Polynomial.X^2 * Polynomial.C d +
        (Polynomial.X^2)^2 * Polynomial.C e) = 0) :
    a = 0 ∧ b = -c ∧ d = 0 ∧ e = 0 := by
  have h : Polynomial.C a * Polynomial.X^1 + Polynomial.C (b+c) * Polynomial.X^2 +
      Polynomial.C d * Polynomial.X^3 + Polynomial.C e * Polynomial.X^4 = 0 := by
    refine Eq.trans ?_ eq
    rw [map_add]
    ring
  have component (i : ℕ) := congrArg (fun f : Polynomial k => f.coeff i) h
  have firstTerm := component 1
  have secondTerm := component 2
  have thirdTerm := component 3
  have lastTerm := component 4
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]
    at firstTerm secondTerm thirdTerm lastTerm
  norm_num at firstTerm secondTerm thirdTerm lastTerm
  exact ⟨firstTerm,eq_neg_of_add_eq_zero_left secondTerm,thirdTerm,lastTerm⟩

theorem column_coefficients (hit : aeval x F.val = 0)
    (along : aeval (binary x y z) F.val = 0) :
    directional x y F.val = 0 ∧ directional x z F.val = -aeval y F.val ∧
      directional y z F.val = 0 ∧ aeval z F.val = 0 := by
  have e := column_expansion x y z F hit (1 : Polynomial k) Polynomial.X (Polynomial.X^2)
  have changeVec : (fun t => (1 : Polynomial k) * algebraMap k (Polynomial k) (x t) +
      (Polynomial.X * algebraMap k (Polynomial k) (y t) +
       Polynomial.X^2 * algebraMap k (Polynomial k) (z t))) = binary x y z := by
    funext i
    rw [one_mul,← add_assoc] <;> rfl
  rw [changeVec,along,one_mul] at e
  exact coefficients _ _ _ _ _ e.symm

private theorem reduced_columns (hit : aeval x F.val = 0)
    (along : aeval (binary x y z) F.val = 0) (A B D : R) :
    aeval (fun t => A * algebraMap k R (x t) +
      (B * algebraMap k R (y t) + D * algebraMap k R (z t))) F.val =
      algebraMap k R (aeval y F.val) * (B^2-A*D) := by
  obtain ⟨d₁,d₂,d₃,d₄⟩ := column_coefficients x y z F hit along
  rw [column_expansion x y z F hit A B D,d₁,d₂,d₃,d₄,map_zero,map_neg]
  ring

private theorem restrict_value (b : Fin (n+1) → One k 2) :
    (restrictForm b F).val = aeval (fun t => (b t).val) F.val := rfl

private theorem plane_columns :
    (fun t => (planeRows x y z t).val) =
      (fun t => (planeA k).val * algebraMap k (MvPolynomial (Fin 3) k) (x t) +
        ((planeB k).val * algebraMap k (MvPolynomial (Fin 3) k) (y t) +
          (planeC k).val * algebraMap k (MvPolynomial (Fin 3) k) (z t))) := by
  rw [MvPolynomial.algebraMap_eq]
  exact funext (planeRows_val x y z)

set_option maxHeartbeats 500000 in
theorem row_restriction (hit : aeval x F.val = 0)
    (along : aeval (binary x y z) F.val = 0) :
    (restrictForm (planeRows x y z) F).val = C (aeval y F.val) * (markingConic k).val := by
  refine (restrict_value F (planeRows x y z)).trans ?_
  refine (congrArg (fun w : Fin (n+1) → MvPolynomial (Fin 3) k => aeval w F.val)
    (plane_columns x y z)).trans ?_
  refine (reduced_columns (R := MvPolynomial (Fin 3) k) x y z F hit along
    (planeA k).val (planeB k).val (planeC k).val).trans ?_
  rw [MvPolynomial.algebraMap_eq,standard_eq]

private theorem scalar_ideal {d : ℕ} (U V : polyGrading k n d) (r : k)
    (nr : r ≠ 0) (eq : U.val = C r * V.val) :
    equationIdeal n d U = equationIdeal n d V := by
  let W (i : Fin (n+1)) : (AlgebraicGeometry.Proj (polyGrading k n)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k n) (X i),isAffineOpen_basicOpen_X (R := k) i⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top W (iSup_basicOpen_X_eq_top k n)
  intro i
  refine (equationIdeal_chart i U).trans (Eq.trans ?_ (equationIdeal_chart i V).symm)
  rw [eq,map_mul,map_mul]
  exact Ideal.span_singleton_mul_left_unit
    ((((isUnit_iff_ne_zero.mpr nr).map (C : k →+* MvPolynomial (Fin (n+1)) k)).map (dehomCoeff k i)).map (sectionsChartEquiv k i)) _

theorem nonzero_restriction {J : Type} (a i j : Fin (n+1)) (xa : x a = 1)
    (nz : minor a i j x y z ≠ 0) (G : J → polyGrading k n 2)
    (hit : ∀ l, aeval x (G l).val = 0) (along : ∀ l, aeval (binary x y z) (G l).val = 0)
    (avoid : ∀ b : Fin (n+1) → k, b a = 0 → (∀ l, aeval b (G l).val = 0) →
      (∀ l, directional x b (G l).val = 0) → b = 0) :
    ∃ l, aeval y (G l).val ≠ 0 := by
  by_contra! bad
  let b (l) := -y a * x l + y l
  have pivot : b a = 0 := by simp only [b,xa,mul_one,neg_add_cancel]
  have hy (l) : aeval y (polarForm x (G l)).val = 0 := by
    have eq := (column_coefficients x y z (G l) (hit l) (along l)).1
    simpa only [polar_direction,Algebra.algebraMap_self_apply] using eq
  have van (l) : aeval b (G l).val = 0 := by
    have e := quadric_translate x (G l) (hit l) y (-y a) 1
    simpa only [b,Algebra.algebraMap_self_apply,one_mul,hy,bad,mul_zero,add_zero] using e
  have dir (l) : directional x b (G l).val = 0 := by
    have e := polar_translate x (G l) (hit l) y (-y a) 1
    rw [hy] at e
    simpa only [b,Algebra.algebraMap_self_apply,one_mul,polar_direction] using e
  have zero := avoid b pivot van dir
  have eq (t) : y t - y a * x t = 0 := by
    rw [sub_eq_add_neg,add_comm,← neg_mul]
    exact congrFun zero t
  exact nz (by rw [minor,eq,eq,zero_mul,zero_mul,sub_self])

/-- The scheme on the plane cut by the selected quadric is the standard smooth conic. -/
theorem selected_plane_cut (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
    (hit : aeval x F.val = 0) (along : aeval (binary x y z) F.val = 0)
    (nz : aeval y F.val ≠ 0) :
    (PanelG.RegularCut.equationIdeal F).comap (embedding (planeRows x y z) span) =
      PanelG.RegularCut.equationIdeal (markingConic k) :=
  (equation_comap (planeRows x y z) span F).trans
    (scalar_ideal _ (markingConic k) _ nz (row_restriction x y z F hit along))

end FanoThreefolds.PanelE.GenusBound.Conic
