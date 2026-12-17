import FanoThreefolds.NativeGenusTenConstructionBoundaryPresentation
import FanoThreefolds.NativeGenusTenConstructionBoundaryOverlap

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen)
open FanoThreefolds.PanelE.GenusSeven.Spinor (affine_point_of_nonzero_sections)
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

private theorem prime_chart (i : Fin 6) (prime : Prime (pivotPolynomial k i 0)) :
    IsDomain Γ((boundary k).subscheme, boundaryOpen k i) := by
  letI : (RingHom.ker (boundaryMap k i)).IsPrime := by
    rw [boundaryMap_kernel]
    exact Ideal.isPrime_span_singleton_of_prime prime
  letI : IsDomain (MvPolynomial (Fin 5) k ⧸ RingHom.ker (boundaryMap k i)) :=
    Ideal.Quotient.isDomain _
  exact (RingHom.quotientKerEquivOfSurjective (boundaryMap_surjective k i)).symm.toMulEquiv.isDomain _

private theorem boundary_coordinates_ne_zero [CharZero k] (i : Fin 6) (hi : i ≠ 0) :
    coordRatio (boundaryEmbedding k) (pivotIndex 1) (pivotIndex i) ≠ 0 := by
  let φ := eval₂Hom (RingHom.id k) (boundaryParameters k)
  have kill : RingHom.ker (boundaryMap k 1) ≤ RingHom.ker φ := by
    rw [boundaryMap_kernel]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (RingHom.mem_ker.mpr (boundary_sample_zero k)))
  rw [← boundaryMap_pivot]
  intro h
  exact boundary_sample_nonzero k i hi (RingHom.mem_ker.mp (kill (RingHom.mem_ker.mpr h)))

theorem boundary_common_point [CharZero k] :
    ∃ x : (boundary k).subscheme, ∀ i : Fin 6, i ≠ 0 → x ∈ boundaryOpen k i := by
  let U := boundaryOpen k 1
  have aff : IsAffineOpen U := isAffineOpen_subschemeChart (boundaryEmbedding k) (pivotIndex 1)
  obtain ⟨x, hx⟩ := affine_point_of_nonzero_sections aff (prime_chart k 1 (boundary_prime_one k))
  refine ⟨x, fun i hi => ?_⟩
  have hit := hx _ (boundary_coordinates_ne_zero k i hi)
  rw [← overlap_eq_basicOpen] at hit
  exact hit.2

private theorem propagate (x : (boundary k).subscheme)
    (hx : ∀ i : Fin 6, i ≠ 0 → x ∈ boundaryOpen k i)
    (i j : Fin 6) (hi : i ≠ 0) (hj : j ≠ 0)
    (edge : Prime (pivotPolynomial k i j) ∧ ¬ pivotPolynomial k i j ∣ pivotPolynomial k i 0)
    (dom : IsDomain Γ((boundary k).subscheme, boundaryOpen k j)) :
    IsDomain Γ((boundary k).subscheme, boundaryOpen k i) := by
  apply domain_from_overlap (boundaryEmbedding k) (pivotIndex i) (pivotIndex j) dom x
    ⟨hx i hi, hx j hj⟩
  rw [← boundaryMap_pivot]
  exact regular_mod_boundary _ (boundaryMap_surjective k i) (boundaryMap_kernel k i) edge.1 edge.2

/-- Charts 1 and 5 are affine four-spaces. On the other charts use the
non-zero-divisors along 3–1, 4–5 and 2–3 to inject into integral overlaps. -/
theorem boundary_chart_domain [CharZero k] (i : Fin 6) (hi : i ≠ 0) :
    IsDomain Γ((boundary k).subscheme, boundaryOpen k i) := by
  obtain ⟨x, hx⟩ := boundary_common_point k
  have d1 := prime_chart k 1 (boundary_prime_one k)
  have d5 := prime_chart k 5 (boundary_prime_five k)
  have d3 := propagate k x hx 3 1 (by decide) (by decide) (edge_three_one k) d1
  fin_cases i
  · exact (hi rfl).elim
  · exact d1
  · exact propagate k x hx 2 3 (by decide) (by decide) (edge_two_three k) d3
  · exact d3
  · exact propagate k x hx 4 5 (by decide) (by decide) (edge_four_five k) d5
  · exact d5

private theorem boundary_cover :
    TopologicalSpace.IsOpenCover (fun i : {i : Fin 6 // i ≠ 0} => boundaryOpen k i.val) := by
  let j := boundaryEmbedding k
  have adj : adjointIdeal k ≤ j.ker := by
    rw [show j = boundaryEmbedding k from rfl, boundary_ker, cut]
    exact le_sup_left
  apply eq_top_iff.mpr
  intro x _
  have cov : x ∈ ⨆ i : Fin 6, subschemeChart j (pivotIndex i) := by
    rw [pivot_cover j adj]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp cov
  have sup : (boundary k).subschemeι x ∈ (boundary k).support :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (boundary k)) _).mp ⟨x, rfl⟩
  have nz : i ≠ 0 := by
    rintro rfl
    exact (mem_boundary k _).mp sup hi
  exact (le_iSup (fun t : {i : Fin 6 // i ≠ 0} => boundaryOpen k t.val) ⟨i, nz⟩) hi

theorem boundary_integral [CharZero k] : IsIntegral (boundary k).subscheme := by
  obtain ⟨x, hx⟩ := boundary_common_point k
  refine PanelB.Plucker.integral_of_common_charts
    (fun i : {i : Fin 6 // i ≠ 0} => boundaryOpen k i.val) (boundary_cover k) ?_ x
    (fun i => hx i.val i.property)
  intro i
  letI := boundary_chart_domain k i.val i.property
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (boundaryEmbedding k)
    (pivotIndex i.val)).isoSpec.inv

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
