import FanoThreefolds.NativeGenusSixConstructionSpecialChartAlgebra
import FanoThreefolds.NativeGenusSixConstructionSpecialFrame
import Mathlib.Logic.Equiv.Fin.Basic

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading X_mem_one)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private theorem rankTwo_coordinates {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : S)
    (hb : letI := φ.toAlgebra
          ∃ b : Module.Basis (Fin 2) R S, b 0 = 1 ∧ b 1 = x) :
    Function.Bijective (fun r : R × R => φ r.1 + φ r.2 * x) := by
  letI := φ.toAlgebra
  obtain ⟨b, h0, h1⟩ := hb
  let e : R × R ≃ S := (finTwoArrowEquiv R).symm.trans b.equivFun.symm.toEquiv
  have val (r : R × R) : e r = φ r.1 + φ r.2 * x := by
    change b.equivFun.symm ![r.1, r.2] = _
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, h0, h1]
    change r.1 • (1 : S) + r.2 • x = _
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]
  exact (congrArg Function.Bijective (funext val)).mp e.bijective

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] [CharZero k] {ι : Type*}

/-- The translated vertex coordinate is a single homogeneous linear form on P⁷. -/
noncomputable def translatedVertexForm (F : polyGrading k 7 2) : polyGrading k 7 1 :=
  ⟨MvPolynomial.X 0, X_mem_one k 7 0⟩ +
    ⟨MvPolynomial.rename Fin.succ (Square.translationForm F).val,
      MvPolynomial.IsHomogeneous.rename_isHomogeneous (Square.translationForm F).property⟩

variable (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)

/-- The global odd coordinate on the original quadratic sheet. -/
noncomputable def translatedVertexSection : Γ(smallAmpleHyperplane (sheetIncl G F), ⊤) :=
  pullbackGlobalSections (sheetIncl G F) (twistingSheaf (polyGrading k 7) 1)
    (degreeSection (polyGrading k 7) 1 (translatedVertexForm F))

theorem translatedVertexSection_on_chart (a : Fin 7) :
    let L := smallAmpleHyperplane (sheetIncl G F)
    let U := sheetChart G F a
    let res := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    res (translatedVertexSection G F) =
      vertexRatio G F a • res (smallAmplePivotSection (sheetIncl G F) a.succ) :=
  imageLinearForm_on_standardChart (sheetIncl G F) a.succ (translatedVertexForm F)

/-- On each direction chart, the pulled-back pivot and this one global odd
section freely generate the hyperplane sections over the actual base chart. -/
theorem basisSections_on_direction (hc : Square.vertexScalar F ≠ 0) (a : Fin 7) :
    let L := smallAmpleHyperplane (sheetIncl G F)
    let U := sheetChart G F a
    let res := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    let φ := baseChartMap G F hc a
    Function.Bijective (fun r : sectionRing G a × sectionRing G a =>
      φ r.1 • res (smallAmplePivotSection (sheetIncl G F) a.succ) +
        φ r.2 • res (translatedVertexSection G F)) := by
  let U := sheetChart G F a
  let L := smallAmpleHyperplane (sheetIncl G F)
  let res := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  let φ := baseChartMap G F hc a
  let e := smallAmplePivotFrame (sheetIncl G F) a.succ U le_rfl
  have basis := rankTwo_coordinates φ (vertexRatio G F a) (chartBasis G F hc a)
  have val (r : sectionRing G a × sectionRing G a) :
      e (φ r.1 + φ r.2 * vertexRatio G F a) =
        φ r.1 • res (smallAmplePivotSection (sheetIncl G F) a.succ) +
          φ r.2 • res (translatedVertexSection G F) := by
    dsimp only [e, res]
    rw [smallAmplePivotFrame_apply (sheetIncl G F) a.succ U le_rfl
      (φ r.1 + φ r.2 * vertexRatio G F a), add_smul, mul_smul, translatedVertexSection_on_chart G F a]
  exact (congrArg Function.Bijective (funext val)).mp (e.bijective.comp basis)

end FanoThreefolds.PanelE.GenusSix.DirectionChart
