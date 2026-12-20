import FanoThreefolds.NativeGenusNineConstructionBoundaryEquation
import FanoThreefolds.NativeGenusNineConstructionCutCharts
import FanoThreefolds.NativeGenusNineConstructionAmbientIntegral
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.DegreeOneZeroLocus

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Transversal
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

noncomputable abbrev bigCoordinate : polyGrading k 13 1 :=
  ⟨X 0, X_mem_degree_one k 0⟩

noncomputable abbrev bigBoundary : (lagrangianIdeal k).subscheme.IdealSheafData :=
  (hyperplaneIdeal k (bigCoordinate k)).comap (lagrangianIdeal k).subschemeι

noncomputable abbrev boundaryEmbedding :=
  (bigBoundary k).subschemeι ≫ (lagrangianIdeal k).subschemeι

theorem boundaryEmbedding_ker :
    (boundaryEmbedding k).ker = lagrangianIdeal k ⊔
      ⨆ _ : Unit, hyperplaneIdeal k (bigCoordinate k) := by
  rw [boundaryEmbedding, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    bigBoundary, Stacks.IdealSheaf.map_comap_of_isClosedImmersion,
    Scheme.IdealSheafData.ker_subschemeι, iSup_const, sup_comm]

theorem mem_bigBoundary (x : (lagrangianIdeal k).subscheme) :
    x ∈ (bigBoundary k).support ↔ x ∉ openChart k (fun _ => false) := by
  rw [bigBoundary, Scheme.IdealSheafData.support_comap]
  have supp := ProjectiveSpectrum.Proj.support_zeroScheme_degreeSection_one
    (polyGrading k 13) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 14) k)
    (bigCoordinate k)
  exact Set.ext_iff.mp supp ((lagrangianIdeal k).subschemeι x)

private theorem image_principal {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) : (Ideal.span {a}).map f = Ideal.span {f a} := by
  rw [Ideal.map_span, Set.image_singleton]

/-- The actual boundary-chart ring is the quotient by the appropriate
principal minor of the symmetric graph, including its scheme structure. -/
noncomputable def boundaryRing (m : Fin 3 → Bool) :
    Γ((bigBoundary k).subscheme, subschemeChart (boundaryEmbedding k) (chartIndex m)) ≃+*
      MvPolynomial (Fin 6) k ⧸ Ideal.span {boundaryPolynomial k m} := by
  let L := fun _ : Unit => bigCoordinate k
  let G := lagrangianIdeal k
  let t := chartIndex m
  let I := relativeLinearIdeal L G t
  let iso := linearCutChartEquiv L G t (boundaryEmbedding k) (boundaryEmbedding_ker k)
  have image : Ideal.span {boundaryPolynomial k m} = I.map (cellRing k m).toRingHom := by
    change _ = ((Ideal.span (Set.range fun _ : Unit => dehomCoeff k t (X 0))).map
      (chartPresentation G.subschemeι t)).map (cellRing k m).toRingHom
    rw [Set.range_const, Ideal.map_span, Set.image_singleton]
    let z : Γ((lagrangianIdeal k).subscheme, openChart k m) :=
      chartPresentation G.subschemeι t (dehomCoeff k t (X 0))
    have last := image_principal (A := Γ((lagrangianIdeal k).subscheme, openChart k m))
      (B := MvPolynomial (Fin 6) k) (cellRing k m).toRingHom z
    exact (congrArg (fun p : MvPolynomial (Fin 6) k => Ideal.span {p})
      (boundaryPolynomial_on_chart (k := k) m).symm).trans last.symm
  exact iso.symm.trans (Ideal.quotientEquiv I _ (cellRing k m) image)

theorem boundary_chart_integral (m : Fin 3 → Bool) (hm : chartIndex m ≠ 0) :
    IsIntegral (subschemeChart (boundaryEmbedding k) (chartIndex m)).toScheme := by
  letI : (Ideal.span {boundaryPolynomial k m}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (prime_boundaryPolynomial m hm)
  letI : IsDomain Γ((bigBoundary k).subscheme, subschemeChart (boundaryEmbedding k) (chartIndex m)) :=
    (boundaryRing k m).toMulEquiv.isDomain _
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (boundaryEmbedding k) (chartIndex m)).isoSpec.inv

private theorem boundary_opens_cover :
    IsOpenCover (fun m : {m : Fin 3 → Bool // chartIndex m ≠ 0} =>
      subschemeChart (boundaryEmbedding k) (chartIndex m.val)) := by
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨m, hm⟩ := (IsOpenCover.mk (iSup_transversal_eq_top k)).exists_mem ((bigBoundary k).subschemeι x)
  have mem : (bigBoundary k).subschemeι x ∈ (bigBoundary k).support :=
    (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (bigBoundary k))
      ((bigBoundary k).subschemeι x)).mp ⟨x, rfl⟩
  have hn : chartIndex m ≠ 0 := by
    intro h
    apply (mem_bigBoundary k _).mp mem
    change (lagrangianIdeal k).subschemeι ((bigBoundary k).subschemeι x) ∈
      Proj.basicOpen (polyGrading k 13) (X (chartIndex m)) at hm
    rwa [h] at hm
  exact (le_iSup (fun m : {m : Fin 3 → Bool // chartIndex m ≠ 0} =>
    subschemeChart (boundaryEmbedding k) (chartIndex m.val)) ⟨m, hn⟩) hm

variable [CharZero k]

theorem boundary_integral : IsIntegral (bigBoundary k).subscheme := by
  obtain ⟨p, hp⟩ := sample_morphism k true
  let s : Spec (.of k) := IsLocalRing.closedPoint k
  have inChart (m : Fin 3 → Bool) (hm : chartIndex m ≠ 0) : p s ∈ openChart k m := by
    let φ := (Scheme.ΓSpecIso (.of k)).inv.hom
    have hu : IsUnit (sampleValues true (chartIndex m) : Γ(Spec (.of k), ⊤)) := by
      rw [← sampleValues_map φ]
      exact (isUnit_iff_ne_zero.mpr (sample_nonzero k true m (fun _ => hm))).map φ
    have top : p ⁻¹ᵁ openChart k m = ⊤ := by
      rw [openChart, ← Scheme.Hom.comp_preimage, hp, Stacks.LinearSystemScheme.coordMor_preimage_basicOpen]
      exact Scheme.basicOpen_of_isUnit _ hu
    exact top.ge (show s ∈ ⊤ from trivial)
  have empty : p ⁻¹ᵁ openChart k (fun _ => false) = ⊥ := by
    rw [openChart, ← Scheme.Hom.comp_preimage, hp, Stacks.LinearSystemScheme.coordMor_preimage_basicOpen]
    exact Scheme.basicOpen_zero (Spec (.of k)) ⊤
  have inside : p s ∈ (bigBoundary k).support := by
    apply (mem_bigBoundary k _).mpr
    intro h
    have here : s ∈ p ⁻¹ᵁ openChart k (fun _ => false) := h
    rw [empty] at here
    exact here
  obtain ⟨x, hx⟩ := (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (bigBoundary k))
    (p s)).mpr inside
  refine FanoThreefolds.PanelB.Plucker.integral_of_common_charts _ (boundary_opens_cover k)
    (fun m => boundary_chart_integral k m.val m.property) x (fun m => ?_)
  change (bigBoundary k).subschemeι x ∈ openChart k m.val
  exact hx.symm ▸ inChart m.val m.property

end FanoThreefolds.PanelE.GenusNine.Transversal
