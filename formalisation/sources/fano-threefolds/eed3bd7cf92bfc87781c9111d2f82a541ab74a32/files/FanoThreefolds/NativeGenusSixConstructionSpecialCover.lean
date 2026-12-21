import FanoThreefolds.NativeGenusSixConstructionSpecialDirectionChart
import FanoThreefolds.NativeGenusSixConstructionVertexCoefficient
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelB.LinearSection

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

private theorem pure_mem_of_directions {n : ℕ}
    (F : homogeneousSubmodule (Fin (n+1)) k 2) (hc : Square.vertexScalar F ≠ 0)
    (P : Ideal (MvPolynomial (Fin (n+1)) k)) (hp : P.IsPrime) (hF : F.val ∈ P)
    (hd : ∀ i : Fin n, X i.succ ∈ P) : X 0 ∈ P := by
  classical
  let c := Square.vertexScalar F
  let t : MvPolynomial (Fin (n+1)) k := monomial (Finsupp.single 0 2) c
  have ht : t.IsHomogeneous 2 := isHomogeneous_monomial c (Finsupp.degree_single 0 2)
  have rem := Coordinates.mem_direction_ideal_of_pure_coefficient_zero (F.val - t)
    ((show F.val.IsHomogeneous 2 from F.2).sub ht)
    (by simp [t, c, Square.vertexScalar])
  have into : Ideal.span ((X : Fin (n+1) → MvPolynomial (Fin (n+1)) k) '' Set.range Fin.succ) ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hd i
  have hterm : t ∈ P := by
    simpa only [sub_sub_cancel] using P.sub_mem hF (into rem)
  have base : C c * (X (0 : Fin (n+1))) ^ 2 ∈ P := by
    rw [C_mul_X_pow_eq_monomial (s := (0 : Fin (n+1))) (a := c) (n := 2)]
    exact hterm
  have sq : X (0 : Fin (n+1)) ^ 2 ∈ P :=
    (P.unit_mul_mem_iff_mem ((isUnit_iff_ne_zero.mpr hc).map (C : k →+* _))).mp base
  rw [pow_two] at sq
  exact (hp.mem_or_mem sq).elim id id

private theorem mem_poly_of_mem_quadric (F : polyGrading k 7 2)
    (x : AlgebraicGeometry.Proj (polyGrading k 7))
    (hx : x ∈ (PanelG.RegularCut.equationIdeal F).support) :
    F.val ∈ x.asHomogeneousIdeal.toIdeal := by
  classical
  let A := polyGrading k 7
  let P := AlgebraicGeometry.Proj A
  let L : P.Modules := twistingSheaf A (2 : ℤ)
  letI hL : Stacks.Ample.IsInvertibleModule P L := PanelG.RegularCut.cutBaseInvertible k 7 2
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
    @FanoThreefolds.recognitionDivisorInvertible P L hL
  have opens : Stacks.Ample.nonvanishingLocus (X := P) L (degreeSection A 2 F) =
      (Proj.basicOpen A F.val : Set P) :=
    Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      A (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 8) k) (d := 1) Nat.one_pos 2 F
  by_contra h
  have here : x ∈ (Proj.basicOpen A F.val : Set P) := h
  exact ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L (degreeSection A 2 F) x).mp
    (opens.symm ▸ here)) hx

/-- The seven direction charts cover the section: the omitted cone vertex violates
the actual quadratic equation, at every scheme point over the original field. -/
theorem specialDirectionCover {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) :
    TopologicalSpace.IsOpenCover
      (fun i : Fin 7 => subschemeChart (closedQuadrics (fullForms G F)).subschemeι i.succ) := by
  classical
  let D := closedQuadrics (fullForms G F)
  apply top_le_iff.mp
  intro y _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  let x := D.subschemeι y
  have inRange : x ∈ Set.range D.subschemeι := ⟨y, rfl⟩
  have support : x ∈ D.support := by
    change x ∈ (D.support : Set _)
    rw [← D.range_subschemeι]
    exact inRange
  have le : PanelG.RegularCut.equationIdeal F ≤ D :=
    le_iSup (fun a => PanelG.RegularCut.equationIdeal (fullForms G F a)) none
  have hF := mem_poly_of_mem_quadric F x (Scheme.IdealSheafData.support_antitone le support)
  obtain ⟨w, hw⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X (R := k) (σ := Fin 8) x
  by_contra h
  have hd (i : Fin 7) : X i.succ ∈ x.asHomogeneousIdeal.toIdeal := by
    by_contra hx
    exact h ⟨i, hx⟩
  have hzero := pure_mem_of_directions F hc x.asHomogeneousIdeal.toIdeal x.isPrime hF hd
  have all (j : Fin 8) : X j ∈ x.asHomogeneousIdeal.toIdeal := Fin.cases hzero hd j
  exact hw (all w)

end FanoThreefolds.PanelE.GenusSix.DirectionChart
