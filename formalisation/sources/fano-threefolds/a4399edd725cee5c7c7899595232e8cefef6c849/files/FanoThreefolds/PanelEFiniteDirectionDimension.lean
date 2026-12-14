import FanoThreefolds.PanelEFiniteProjectionChart
import FanoThreefolds.PanelEProjectedCutRatioTransport

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Dimension measured in the actual stalk at the generic point, with the action
of the original coefficient field obtained from the structure morphism. -/
theorem dimension_eq_functionField_trdeg {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    letI := (projectedGenericCoefficients p).toAlgebra
    topologicalKrullDim X = (Cardinal.toENat (Algebra.trdeg k X.functionField) : WithBot ℕ∞) := by
  let η := genericPoint X
  letI := (projectedGenericCoefficients p).toAlgebra
  letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation η).hom.toAlgebra
  let r : X.functionField ≃+* X.residueField η := RingEquiv.ofBijective (X.residue η).hom
    ⟨(X.residue η).hom.injective, X.residue_surjective η⟩
  let e : X.functionField ≃ₐ[k] X.residueField η := { r with commutes' _ := rfl }
  exact (topologicalKrullDim_eq_trdeg_residueField k X p η (genericPoint_spec X)).trans
    (congrArg (fun d : Cardinal.{u} => (d.toENat : WithBot ℕ∞)) e.trdeg_eq.symm)

set_option maxHeartbeats 700000 in
/-- The ratios of independent affine generators on the actual embedded image
have full dimension when there are more generators than the dimension of the
smooth degree-one source. The equality uses the original structure morphism. -/
theorem degreeOneChart_directionDimension_eq
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] [IsFinite f] [Smooth (f ≫ q)]
    (deg : degreeOver f = 1) (U : Y.Opens) (aff : IsAffineOpen U) [Nonempty U]
    {n m : ℕ} (dim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (x : Fin m → Γ(Y,U)) (o : Fin m) (more : n < m) :
    letI := (projectionChartCoefficients q U).hom.toAlgebra
    letI := (projectedGenericCoefficients (f ≫ q)).toAlgebra
    Algebra.adjoin k (Set.range x) = ⊤ → LinearIndependent k x →
      (Cardinal.toENat (Algebra.trdeg k (directionField k
        (fun t => dominantFunctionFieldMap f (Y.germToFunctionField U (x t))) o)) : WithBot ℕ∞) =
        topologicalKrullDim X := by
  letI := (projectionChartCoefficients q U).hom.toAlgebra
  letI := (projectedGenericCoefficients (f ≫ q)).toAlgebra
  have h := degreeOneFiniteImage_directionDimension q f deg U aff dim x o more
  dsimp only at h
  rw [projected_chart_coefficients_eq q f U] at h
  intro span ind
  let D := directionField k (fun t => dominantFunctionFieldMap f (Y.germToFunctionField U (x t))) o
  have equal : Algebra.trdeg k D = Algebra.trdeg k X.functionField :=
    le_antisymm (trdeg_le_of_injective D.val D.val.injective) (le_of_not_gt (h span ind))
  exact (congrArg (fun d : Cardinal.{u} => (d.toENat : WithBot ℕ∞)) equal).trans
    (dimension_eq_functionField_trdeg (f ≫ q)).symm

set_option maxHeartbeats 700000 in
/-- The same affine direction field still measures the original dimension on
*any* dominant source and any nonempty open mapping to the chosen chart.
In particular one may pass to the complement of a finite marked fibre. -/
theorem degreeOneChart_directionDimension_onDominant
    {k : Type u} [Field k] [IsAlgClosed k] {X Y V : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral V]
    (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] [IsFinite f] [Smooth (f ≫ q)]
    (deg : degreeOver f = 1) (g : V ⟶ Y) [IsDominant g] (s : V ⟶ Spec (.of k)) (triangle : g ≫ q = s)
    (U : Y.Opens) (aff : IsAffineOpen U) [hu : Nonempty U]
    (W : V.Opens) [Nonempty W] (overU : W ≤ g ⁻¹ᵁ U)
    {n m : ℕ} (dim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (x : Fin m → Γ(Y,U)) (o : Fin m) (more : n < m) :
    letI := (projectionChartCoefficients q U).hom.toAlgebra
    letI := (projectedGenericCoefficients s).toAlgebra
    Algebra.adjoin k (Set.range x) = ⊤ → LinearIndependent k x →
      (Cardinal.toENat (Algebra.trdeg k (directionField k
        (fun t => V.germToFunctionField W (g.appLE U W overU (x t))) o)) : WithBot ℕ∞) =
        topologicalKrullDim X := by
  classical
  letI := (projectionChartCoefficients q U).hom.toAlgebra
  letI := (projectedGenericCoefficients q).toAlgebra
  letI := (projectedGenericCoefficients (f ≫ q)).toAlgebra
  letI := (projectedGenericCoefficients s).toAlgebra
  let A := f ⁻¹ᵁ U
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  let y := Classical.choice hu
  obtain ⟨z,hz⟩ := f.surjective y.1
  have mem : z ∈ A := by change f z ∈ U; rw [hz]; exact y.2
  letI : Nonempty A := ⟨⟨z,mem⟩⟩
  have eq : (fun t => X.germToFunctionField A (f.appLE U A le_rfl (x t))) =
      fun t => dominantFunctionFieldMap f (Y.germToFunctionField U (x t)) := by
    funext t
    exact (dominantFunctionFieldMap_germToFunctionField_of_mem f z U mem A mem le_rfl (x t)).symm
  have toX := projected_direction_trdeg_pullback q (f ≫ q) f rfl U A le_rfl x o
  rw [eq] at toX
  have toV := projected_direction_trdeg_pullback q s g triangle U W overU x o
  intro span ind
  exact (congrArg (fun d : Cardinal.{u} => (d.toENat : WithBot ℕ∞)) (toV.symm.trans toX)).trans
    (degreeOneChart_directionDimension_eq q f deg U aff dim x o more span ind)

end FanoThreefolds.PanelE
