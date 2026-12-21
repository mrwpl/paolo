import FanoThreefolds.PanelEPointCurveCoefficientDomain
import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleFibres

open CategoryTheory AlgebraicGeometry
open Stacks.ProjectiveChart Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped TensorProduct

noncomputable section
namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ)
  (F : ∀ a, polyGrading k n (d a)) (K : Type v) [Field K] [Algebra k K]

attribute [local instance] chartAlgebra MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The inverse image of a coordinate chart under the continuous coefficient
map is the chart with the same variable on the new projective scheme. -/
theorem coefficientProjMap_mem_chart
    (z : AlgebraicGeometry.Proj (quotientGrading
      (equationsIdeal d (extendForms d F (algebraMap k K))))) (i : Fin (n+1)) :
    coefficientProjMap d F K z ∈ subschemeChart (quotientInclusion (equationsIdeal d F)) i ↔
      z ∈ subschemeChart
        (quotientInclusion (equationsIdeal d (extendForms d F (algebraMap k K)))) i := by
  let I := equationsIdeal d F
  let J := equationsIdeal d (extendForms d F (algebraMap k K))
  let f := coefficientGradedHom d F K
  let z' : ProjectiveSpectrum (quotientGrading J) := z
  have e : f (quotientMk I (MvPolynomial.X i)) = quotientMk J (MvPolynomial.X i) := by
    change coefficientConeRingHom d F K (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) =
      Ideal.Quotient.mk J.toIdeal (MvPolynomial.X i)
    exact (coefficientConeRingHom_mk d F K (MvPolynomial.X i)).trans
      (congrArg (Ideal.Quotient.mk J.toIdeal) (MvPolynomial.map_X (algebraMap k K) i))
  change f (quotientMk I (MvPolynomial.X i)) ∉ z'.asHomogeneousIdeal ↔
    quotientMk J (MvPolynomial.X i) ∉ z'.asHomogeneousIdeal
  rw [e]

private theorem irreducible_of_common_chart_point {T ι : Type*} [TopologicalSpace T]
    (U : ι → TopologicalSpace.Opens T) (cover : ∀ x, ∃ i, x ∈ U i)
    (z : T) (through : ∀ i, (U i : Set T).Nonempty → z ∈ U i)
    (ir : ∀ i, (U i : Set T).Nonempty → IsIrreducible (U i : Set T)) :
    IrreducibleSpace T := by
  obtain ⟨j, hj⟩ := cover z
  have dense : closure (U j : Set T) = Set.univ := Set.eq_univ_of_forall fun y => by
    obtain ⟨i, hi⟩ := cover y
    have hit : ((U i : Set T) ∩ U j).Nonempty := ⟨z, through i ⟨y, hi⟩, hj⟩
    have sub := subset_closure_inter_of_isPreirreducible_of_isOpen
      (ir i ⟨y, hi⟩).2 (U j).isOpen hit
    exact closure_mono Set.inter_subset_right (sub hi)
  have whole : IsIrreducible (Set.univ : Set T) :=
    (congrArg (fun V : Set T => IsIrreducible V) dense).mp (ir j ⟨z, hj⟩).closure
  exact (irreducibleSpace_def T).2 whole

variable [IsAlgClosed k]
variable [IsIntegral (AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F)))]

/-- Each inhabited affine chart of the coefficient extension is the spectrum
of a domain. This uses the sections of the open, so the given homogeneous
ideal can have components supported at the irrelevant ideal. -/
theorem coefficientExtension_chartIntegral (i : Fin (n+1))
    (ne : (subschemeChart
      (quotientInclusion (equationsIdeal d (extendForms d F (algebraMap k K)))) i :
      Set (AlgebraicGeometry.Proj (quotientGrading
        (equationsIdeal d (extendForms d F (algebraMap k K)))))).Nonempty) :
    IsIntegral (subschemeChart
      (quotientInclusion (equationsIdeal d (extendForms d F (algebraMap k K)))) i).toScheme := by
  obtain ⟨z, hz⟩ := ne
  letI : Nonempty (subschemeChart (quotientInclusion (equationsIdeal d F)) i) :=
    ⟨⟨coefficientProjMap d F K z, (coefficientProjMap_mem_chart d F K z i).2 hz⟩⟩
  letI : IsDomain (chartSections d F i) :=
    IsIntegral.component_integral (subschemeChart (quotientInclusion (equationsIdeal d F)) i)
  letI : IsDomain (K ⊗[k] chartSections d F i) :=
    isDomain_tensorProduct_of_isAlgClosed k K (chartSections d F i)
  let F' := extendForms d F (algebraMap k K)
  let e := chartScalarExtension d F K i
  letI : IsDomain (chartSections d F' i) :=
    MulEquiv.isDomain (K ⊗[k] chartSections d F i) e.symm.toRingEquiv.toMulEquiv
  let h := isAffineOpen_subschemeChart (quotientInclusion (equationsIdeal d F')) i
  letI : IsIntegral (Spec (chartSections d F' i)) := inferInstance
  exact IsIntegral.of_isIso h.isoSpec.inv

/-- Integrality of the literal projective equations ascends from an
algebraically closed coefficient field to any field extension, including one
in an independent universe. -/
theorem integral_coefficientExtension_of_isAlgClosed :
    IsIntegral (AlgebraicGeometry.Proj (quotientGrading
      (equationsIdeal d (extendForms d F (algebraMap k K))))) := by
  let Y := AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F))
  let F' := extendForms d F (algebraMap k K)
  let Z := AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F'))
  let U := subschemeChart (quotientInclusion (equationsIdeal d F))
  let V := subschemeChart (quotientInclusion (equationsIdeal d F'))
  let φ := coefficientProjMap d F K
  have cover (y : Z) : ∃ i, y ∈ V i := by
    have h : y ∈ ⨆ i, V i := by rw [show ⨆ i, V i = ⊤ from iSup_subschemeChart_eq_top _]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp h
  obtain ⟨z, hz⟩ := coefficientProjMap_surjective d F K (genericPoint Y)
  have through (i : Fin (n+1)) (ne : (V i : Set Z).Nonempty) : z ∈ V i := by
    obtain ⟨y, hy⟩ := ne
    apply (coefficientProjMap_mem_chart d F K z i).mp
    rw [hz]
    exact (genericPoint_specializes (φ y)).mem_open (U i).isOpen
      ((coefficientProjMap_mem_chart d F K y i).mpr hy)
  letI : IrreducibleSpace Z := irreducible_of_common_chart_point V cover z through fun i ne => by
    letI : IsIntegral (V i).toScheme := coefficientExtension_chartIntegral d F K i ne
    letI : IrreducibleSpace (V i : Set Z) := (inferInstance : IrreducibleSpace (V i).toScheme)
    exact IsIrreducible.of_subtype
  have stalkred (y : Z) : _root_.IsReduced (Z.presheaf.stalk y) := by
    obtain ⟨i, hi⟩ := cover y
    let y' : (V i).toScheme := ⟨y, hi⟩
    letI : IsIntegral (V i).toScheme := coefficientExtension_chartIntegral d F K i ⟨y, hi⟩
    change _root_.IsReduced (Z.presheaf.stalk ((V i).ι y'))
    let f := (V i).ι.stalkMap y'
    exact isReduced_of_injective f.hom (asIso f).commRingCatIsoToRingEquiv.injective
  letI : ∀ y : Z, _root_.IsReduced (Z.presheaf.stalk y) := stalkred
  letI : AlgebraicGeometry.IsReduced Z := isReduced_of_isReduced_stalk Z
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end FanoThreefolds.PanelE.PointProjAtlas
