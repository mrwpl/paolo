import FanoThreefolds.NativeGenusTwelveConstructionReferenceCurve
import FanoThreefolds.NativeGenusTwelveConstructionReferencePicard
import FanoThreefolds.PanelGRegularCutNumerics
import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections

open AlgebraicGeometry CategoryTheory Opposite Stacks.ProjectiveChart
open FanoThreefolds.PanelG.RegularCut
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] cutBaseInvertible cutTwistInvertible
  FanoThreefolds.recognitionDivisorInvertible MvPolynomial.gradedAlgebra
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable (k : Type u) [Field k]

abbrev lastDivisor := divisor (curveEmbedding k) (lastRow k)
abbrev slice := (lastDivisor k).subscheme
abbrev sliceEmbedding := cutMap (curveEmbedding k) (lastRow k)
abbrev sliceBase := sliceEmbedding k ≫ projToSpecCoeff k orderedDimension
abbrev sliceRing := Γ(slice k,cell (sliceEmbedding k) q)

theorem slice_kernel : sliceIdeal k ≤ (sliceEmbedding k).ker := by
  rw [sliceEmbedding,cutMap_ker,curveEmbedding,cutMap_ker,boundary_ker,sliceIdeal]
  apply sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left))
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  · exact le_sup_right.trans le_sup_left
  · exact le_sup_right

theorem slice_top [CharZero k] : cell (sliceEmbedding k) q = ⊤ :=
  slice_cover (sliceEmbedding k) (slice_kernel k)

theorem last_support [CharZero k] (x : (curve k).subscheme) (hx : x ∈ (lastDivisor k).support) :
    x ∈ cell (curveEmbedding k) q := by
  have inRange : x ∈ Set.range (lastDivisor k).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z,rfl⟩ := inRange
  change z ∈ cell (sliceEmbedding k) q
  rw [slice_top]
  trivial

/-- The curve may be reducible. Near the whole support of its final cut the
computed principal equation is regular on the original scheme chart. -/
theorem last_cartier [IsAlgClosed k] [CharZero k] :
    Stacks.Divisors.IsEffectiveCartierDivisor (lastDivisor k) := by
  let Z := (curve k).subscheme
  let j := curveEmbedding k
  let V : Z.affineOpens := ⟨cell j q, isAffineOpen_subschemeChart j (position q)⟩
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_mem_support
  intro x hx
  refine ⟨V,readForm j (lastRow k) q,last_support k x hx,?_,last_regular_on_q k⟩
  change ((rowIdeal (lastRow k)).comap j).ideal V = _
  rw [Stacks.IdealSheaf.ideal_comap_appLE (rowIdeal (lastRow k)) j (pivotOpen k q) V le_rfl,
    row_ideal_pivot, Ideal.map_span, Set.image_singleton, Scheme.Hom.appLE_eq_app] <;> rfl

theorem last_regular [IsAlgClosed k] [CharZero k] :
    IsRegularSection _ _ (cutSection (curveEmbedding k) ⟨1,lastRow k⟩) := by
  apply (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).mp
  change Stacks.Divisors.IsEffectiveCartierDivisor (cutIdeal (curveEmbedding k) ⟨1,lastRow k⟩)
  rw [cutIdeal_eq_comap]
  exact last_cartier k

variable {k}

abbrev power {Z : Scheme.{u}} (j : Z ⟶ Plane k) [IsClosedImmersion j] (n : ℕ)
    (hd : topologicalKrullDim Z ≤ n) : ℤ :=
  intersectionNumber k (projToSpecCoeff k orderedDimension) j n hd
    (fun _ => twistingSheaf (polyGrading k orderedDimension) 1)

theorem linear_degree_step {Z : Scheme.{u}} (j : Z ⟶ Plane k) [IsClosedImmersion j]
    (l : LinearForm k) (reg : IsRegularSection _ _ (cutSection j ⟨1,l⟩))
    (n : ℕ) (hd : topologicalKrullDim Z ≤ (n+1 : ℕ)) :
    ∃ dz : topologicalKrullDim (divisor j l).subscheme ≤ n,
      power (cutMap j l) n dz = power j (n+1) hd := by
  obtain ⟨hD,step⟩ := projectiveRegularCut_degree_step j ⟨1,l⟩ reg n hd
  have transport (D : Z.IdealSheafData) (rel : D = cutIdeal j ⟨1,l⟩) :
      ∃ dz : topologicalKrullDim D.subscheme ≤ n,
        power (D.subschemeι ≫ j) n dz = power j (n+1) hd := by
    subst D
    refine ⟨hD,?_⟩
    simpa only [Nat.cast_one, one_mul] using step
  exact transport (divisor j l) (cutIdeal_eq_comap j ⟨1,l⟩).symm

variable (k) [IsAlgClosed k] [CharZero k]

theorem degree_by_slice :
    ∃ dz : topologicalKrullDim (slice k) ≤ (0 : ℕ),
      power (sliceEmbedding k) 0 dz = power (inclusion k) 3 (dimension k).le := by
  obtain ⟨d₁,h₁⟩ := linear_degree_step (inclusion k) (axis k p) (p_regular k) 2 (dimension k).le
  obtain ⟨d₂,h₂⟩ := linear_degree_step (boundaryEmbedding k) (axis k r) (r_regular k) 1 d₁
  obtain ⟨d₃,h₃⟩ := linear_degree_step (curveEmbedding k) (lastRow k) (last_regular k) 0 d₂
  exact ⟨d₃,h₃.trans (h₂.trans h₁)⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
