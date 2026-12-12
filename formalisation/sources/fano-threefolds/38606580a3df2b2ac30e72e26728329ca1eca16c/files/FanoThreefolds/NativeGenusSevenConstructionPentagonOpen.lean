import FanoThreefolds.NativeGenusSevenConstructionPentagonRows
import FanoThreefolds.PanelEPointProjAtlas

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Pentagon
open Spinor
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

abbrev inclusion (k : Type u) [Field k] := (testIdeal k).subschemeι
abbrev Slice (k : Type u) [Field k] := (testIdeal k).subscheme

variable (k : Type u) [Field k]

theorem test_relations (j : Fin 16) :
    cartanValue (coordRatio (inclusion k) j) = 0 ∧ rowValue (coordRatio (inclusion k) j) = 0 := by
  let φ := (chartPresentation (inclusion k) j).comp (dehomCoeff k j)
  have zero (a : Fin 10 ⊕ Fin 10) : φ (family k a).val = 0 := by
    change chartPresentation (inclusion k) j (dehomCoeff k j (family k a).val) = 0
    apply RingHom.mem_ker.mp
    rw [show RingHom.ker (chartPresentation (inclusion k) j) = _ from formsChartKernel familyDegree (family k) j]
    exact Ideal.subset_span ⟨a, rfl⟩
  constructor
  · funext a
    exact (evalCartanHom φ a).symm.trans (zero (.inl a))
  · funext a
    exact (eval_rows φ a).symm.trans (zero (.inr a))

theorem rowValue_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : Fin 16 → R) :
    φ ∘ rowValue z = rowValue (φ ∘ z) := by
  funext i
  fin_cases i <;> simp [rowValue]

/-- The scalar is a unit on every actual affine slice chart. The residue-field
argument also applies when that chart ring is nonreduced or the zero ring. -/
theorem scalar_unit_on_chart (j : Fin 16) : IsUnit (coordRatio (inclusion k) j 0) := by
  let z := coordRatio (inclusion k) j
  obtain ⟨hz, hr⟩ := test_relations k j
  have hj : z j = 1 := by
    change chartPresentation (inclusion k) j (dehomCoeff k j (X j)) = 1
    rw [dehomCoeff_X_self, map_one]
  by_contra hn
  have proper : Ideal.span {z 0} ≠ ⊤ := fun h => hn (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨P, hP, leP⟩ := Ideal.exists_le_maximal _ proper
  letI : P.IsMaximal := hP
  letI := Ideal.Quotient.field P
  let φ := Ideal.Quotient.mk P
  have h0 : (φ ∘ z) 0 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (leP (Ideal.subset_span (Set.mem_singleton _)))
  have eqs : cartanValue (φ ∘ z) = 0 := by
    funext i
    exact (cartanValue_map φ z i).symm.trans ((congrArg φ (congrFun hz i)).trans φ.map_zero)
  have lin : rowValue (φ ∘ z) = 0 := by
    funext i
    exact (congrFun (rowValue_map φ z) i).symm.trans ((congrArg φ (congrFun hr i)).trans φ.map_zero)
  have allzero := no_zero_scalar (φ ∘ z) eqs lin h0
  have zeroAtPivot : φ (z j) = 0 := congrFun allzero j
  have oneInKernel : Ideal.Quotient.mk P 1 = 0 := (congrArg φ hj).symm.trans zeroAtPivot
  exact hP.isPrime.one_notMem (Ideal.Quotient.eq_zero_iff_mem.mp oneInKernel)

theorem scalar_open_top : subschemeChart (inclusion k) (0 : Fin 16) = ⊤ := by
  apply top_unique
  rw [← iSup_subschemeChart_eq_top (inclusion k)]
  apply iSup_le
  intro j
  exact inf_eq_left.mp ((overlap_eq_basicOpen (inclusion k) j 0).trans
    (Scheme.basicOpen_of_isUnit (Slice k) (scalar_unit_on_chart k j)))

theorem slice_affine : IsAffine (Slice k) := by
  have ha := isAffineOpen_subschemeChart (inclusion k) (0 : Fin 16)
  rw [scalar_open_top] at ha
  letI : IsAffine ((⊤ : (Slice k).Opens).toScheme) := ha
  exact IsAffine.of_isIso (Slice k).topIso.inv

end
end FanoThreefolds.PanelE.GenusSeven.Pentagon
