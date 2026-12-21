import FanoThreefolds.NativeGenusSixConstructionConeIdeals
import FanoThreefolds.NativeGenusSixConstructionVertexPoint
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth
import Mathlib.RingTheory.MvPolynomial.Ideal

open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart

universe u

namespace FanoThreefolds.PanelE.GenusSix.Vertex

attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

theorem dehom_vertexRename (F : MvPolynomial (Fin 10) k) :
    dehomCoeff k (0 : Fin 11) (rename Fin.succ F) = F := by
  have maps : (dehomCoeff k (0 : Fin 11)).comp (rename (R := k) Fin.succ).toRingHom =
      RingHom.id (MvPolynomial (Fin 10) k) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [dehomCoeff_eq_aeval]
    · change dehomCoeff k (0 : Fin 11) (rename Fin.succ (X i)) = X i
      rw [rename_X]
      exact dehomCoeff_X_succAbove k (0 : Fin 11) i
  exact DFunLike.congr_fun maps F

private theorem equation_at_chart {d : ℕ} (F : polyGrading k 10 d) :
    (PanelG.RegularCut.equationIdeal F).ideal (chart k) =
      Ideal.span {affineEquiv k (dehomCoeff k (0 : Fin 11) F.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (PanelG.RegularCut.equationIdeal F),
    Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F _ (Scheme.IdealSheafData.ker_subschemeι _) 0

theorem equation_at_vertex {d : ℕ} (F : polyGrading k 10 d) :
    AlgebraicGeometry.IdealSheafData.stalk (PanelG.RegularCut.equationIdeal F) (point k) =
      Ideal.span {polynomialGerm k (dehomCoeff k (0 : Fin 11) F.val)} := by
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ _ (chart k) (point_mem_chart k),
    equation_at_chart, Ideal.map_span, Set.image_singleton] <;> rfl

private theorem stalk_iSup_equations {m d : ℕ} (F : Fin m → polyGrading k 10 d) :
    AlgebraicGeometry.IdealSheafData.stalk
        (⨆ i, PanelG.RegularCut.equationIdeal (F i)) (point k) =
      Ideal.span (Set.range (fun i => polynomialGerm k (dehomCoeff k (0 : Fin 11) (F i).val))) := by
  rw [Ideal.span_range_eq_iSup]
  calc
    _ = ⨆ i, AlgebraicGeometry.IdealSheafData.stalk
          (PanelG.RegularCut.equationIdeal (F i)) (point k) := by
      rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ _ (chart k) (point_mem_chart k),
        Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.map_iSup]
      exact iSup_congr fun i => (AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ
        (PanelG.RegularCut.equationIdeal (F i)) (point k) (chart k) (point_mem_chart k)).symm
    _ = _ := iSup_congr fun i => equation_at_vertex k (F i)

/-- The plane is cut out by the three given linear germs at the specified point. -/
theorem linear_stalk_generated (L : Fin 3 → polyGrading k 10 1)
    (v : ambient k) (hv : v = point k) :
    ∃ a : Fin 3 → (ambient k).presheaf.stalk v,
      AlgebraicGeometry.IdealSheafData.stalk (linearIdeal L) v = Ideal.span (Set.range a) := by
  subst v
  exact ⟨_, stalk_iSup_equations k L⟩

private theorem homogeneous_order (F : MvPolynomial (Fin 10) k) (hF : F.IsHomogeneous 2) :
    polynomialGerm k F ∈ maximalIdeal ((ambient k).presheaf.stalk (point k)) ^ 2 := by
  have hvars : Ideal.map (polynomialGerm k) (idealOfVars (Fin 10) k) ≤
      maximalIdeal ((ambient k).presheaf.stalk (point k)) := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact variable_germ_mem k i
  have hpol : F ∈ idealOfVars (Fin 10) k ^ 2 :=
    (mem_pow_idealOfVars_iff' 2 F).mpr fun m hm => hF.coeff_eq_zero (Nat.ne_of_lt hm)
  have himage := Ideal.mem_map_of_mem (polynomialGerm k) hpol
  rw [Ideal.map_pow] at himage
  exact (pow_le_pow_left' hvars 2) himage

/-- All five actual cone equations vanish to order at least two in the
ten-dimensional regular local ring at the projective vertex. -/
theorem cone_stalk_le_square (v : ambient k) (hv : v = point k) :
    AlgebraicGeometry.IdealSheafData.stalk (coneIdeal k) v ≤
      maximalIdeal ((ambient k).presheaf.stalk v) ^ 2 := by
  subst v
  rw [coneIdeal, stalk_iSup_equations]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change polynomialGerm k (dehomCoeff k (0 : Fin 11)
      (rename Fin.succ (PanelB.pluckerQuadrics k i).val)) ∈ _
  rw [dehom_vertexRename]
  exact homogeneous_order k _ (PanelB.pluckerQuadrics k i).property

end FanoThreefolds.PanelE.GenusSix.Vertex
