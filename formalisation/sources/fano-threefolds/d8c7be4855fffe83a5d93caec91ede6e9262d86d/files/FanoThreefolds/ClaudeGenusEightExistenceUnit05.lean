import FanoThreefolds.ClaudeGenusEightExistenceUnit01
import FanoThreefolds.ClaudeGenusEightExistenceUnit04
import FanoThreefolds.NativeDeformationGenusEightExport
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Reduction of the existence box to a single geometric witness over each original field:
an open of the universal family which is smooth of relative dimension three over the
coefficient space and contains the whole fibre over one independent rational point. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.Claude20261209.GenusEight
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- The coefficient minor of five chosen columns. -/
def minorPoly (k : Type u) [CommRing k] (s : Fin 5 ↪ Fin 15) : Coeff k :=
  (Matrix.of fun i j : Fin 5 => (MvPolynomial.X (i, s j) : Coeff k)).det

def indepOpen (k : Type u) [CommRing k] : (Space k).Opens :=
  ⨆ s : Fin 5 ↪ Fin 15, PrimeSpectrum.basicOpen (minorPoly k s)

theorem mem_basicOpen_point (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 5 → Lin K) (r : Coeff k) :
    point k L (IsLocalRing.closedPoint K) ∈ (PrimeSpectrum.basicOpen r : (Space k).Opens) ↔
      specialize k L r ≠ 0 := by
  change r ∉ (PrimeSpectrum.comap (specialize k L) (IsLocalRing.closedPoint K)).asIdeal ↔ _
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change ¬ specialize k L r ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]

theorem specialize_minor (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 5 → Lin K) (s : Fin 5 ↪ Fin 15) :
    specialize k L (minorPoly k s) =
      (Matrix.of fun i j : Fin 5 => (L i).val.coeff (Finsupp.single (s j) 1)).det := by
  rw [minorPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [specialize]

theorem linearIndependent_of_minor {K : Type u} [Field K] (L : Fin 5 → Lin K)
    (s : Fin 5 ↪ Fin 15)
    (h : (Matrix.of fun i j : Fin 5 => (L i).val.coeff (Finsupp.single (s j) 1)).det ≠ 0) :
    LinearIndependent K L := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hv : Matrix.vecMul g (Matrix.of fun i j : Fin 5 => (L i).val.coeff (Finsupp.single (s j) 1)) = 0 := by
    funext j
    have hj := congrArg (fun p : Lin K => p.val.coeff (Finsupp.single (s j) 1)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] at hj
    simpa [Matrix.vecMul, dotProduct] using hj
  have := Matrix.eq_zero_of_vecMul_eq_zero h hv
  intro i
  exact congrFun this i

instance project_proper (k : Type u) [CommRing k] : IsProper (Ring.project k) := by
  haveI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff (Coeff k) 14
  dsimp only [Ring.project]
  infer_instance

/-- The geometric witness over one original field. -/
def Witness (k : Type u) [Field k] : Prop :=
  ∃ D : (Ring.univ k).subscheme.Opens, SmoothOfRelativeDimension 3 (D.ι ≫ Ring.project k) ∧
    ∃ L₀ : Fin 5 → Lin k,
      (∀ x, Ring.project k x = point k L₀ (IsLocalRing.closedPoint k) → x ∈ D) ∧
      (∃ x, Ring.project k x = point k L₀ (IsLocalRing.closedPoint k)) ∧
      ∃ s : Fin 5 ↪ Fin 15, specialize k L₀ (minorPoly k s) ≠ 0

theorem statement_of_witness
    (H : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k], Witness k) :
    GenusEightExistenceStatement.{u} := by
  refine ⟨by simp [Index], ?_⟩
  intro k _ _ _
  obtain ⟨D, smD, L₀, all₀, some₀, s₀, minor₀⟩ := H k
  let f := Ring.project k
  haveI : Smooth (D.ι ≫ f) := SmoothOfRelativeDimension.smooth 3 _
  let image : (Space k).Opens := ⟨Set.range (D.ι ≫ f), (D.ι ≫ f).isOpenMap.isOpen_range⟩
  refine ⟨Locus.avoidOpen f D ⊓ image ⊓ indepOpen k, ⟨L₀, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
  · exact (Locus.mem_avoidOpen_iff f D _).mpr all₀
  · obtain ⟨x, hx⟩ := some₀
    exact ⟨⟨x, all₀ x hx⟩, hx⟩
  · exact Opens.mem_iSup.mpr ⟨s₀, (mem_basicOpen_point k L₀ _).mpr minor₀⟩
  intro K _ _ _ _ L mem
  obtain ⟨⟨avoid, ⟨y, hy⟩⟩, indep⟩ := mem
  obtain ⟨s, hs⟩ := Opens.mem_iSup.mp indep
  have lin : LinearIndependent K L :=
    linearIndependent_of_minor L s ((specialize_minor k L s) ▸ (mem_basicOpen_point k L _).mp hs)
  obtain ⟨g, sq⟩ := Ring.fibre_cartesian k L
  haveI sm : SmoothOfRelativeDimension 3 ((cutIdeal L).subschemeι ≫ projToSpecCoeff K 14) :=
    Locus.smoothOfRelativeDimension_of_isPullback_avoid f D 3 (point k L)
      (fun p => by rw [Subsingleton.elim p (IsLocalRing.closedPoint K)]; exact avoid) g _ sq
  haveI ne : Nonempty (cutIdeal L).subscheme :=
    Locus.nonempty_of_isPullback_image f D (point k L) g _ sq ⟨D.ι y, y.2, hy⟩
  have dim : topologicalKrullDim (cutIdeal L).subscheme = 3 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3
      ((cutIdeal L).subschemeι ≫ projToSpecCoeff K 14)
  refine ⟨lin, ne, dim, sm, ?_⟩
  exact API20261208.GenusEight.genusEightConstructionStatement_proved.{u} K _
    (cutIdeal L).subschemeι L lin (Scheme.IdealSheafData.ker_subschemeι _)
    (SmoothOfRelativeDimension.smooth 3 _) dim

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight
