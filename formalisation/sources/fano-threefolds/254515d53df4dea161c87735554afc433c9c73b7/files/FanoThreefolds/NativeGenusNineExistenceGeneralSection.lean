import FanoThreefolds.NativeGenusNineExistenceFibres
import MMP.AlgebraicGeometry.Bertini.GeneralHyperplane

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (linearForm coe_linearForm exists_polynomial_inter_hyperplanes)

universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

def formsOfCoefficients {k : Type u} [Field k] (a : Index → k) (i : Fin 3) : Form k :=
  linearForm (fun j : Fin 14 => a (i,j))

theorem coefficient_formsOfCoefficients {k : Type u} [Field k] (a : Index → k) (i : Fin 3) (j : Fin 14) :
    (formsOfCoefficients a i).val.coeff (Finsupp.single j 1) = a (i,j) := by
  classical
  change ((linearForm (fun j : Fin 14 => a (i,j)) : MvPolynomial (Fin 14) k).coeff _) = _
  rw [coe_linearForm, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_smul]
  · intro b _ ne
    simp [coeff_smul, coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), ne]
  · simp

private theorem actualHyperplane {k : Type u} [Field k] (l : Form k) :
    hyperplaneIdeal k l = Stacks.ProjectiveSpace.hyperplane l := rfl

private theorem support_intersection {k : Type u} [Field k] (L : Fin 3 → Form k) :
    ((sectionIdeal k L).support : Set (AlgebraicGeometry.Proj (polyGrading k 13))) =
      Set.range (lagrangianIdeal k).subschemeι ∩
        ⋂ i, ((Stacks.ProjectiveSpace.hyperplane (L i)).support : Set _) := by
  rw [sectionIdeal, Scheme.IdealSheafData.support_sup, Scheme.IdealSheafData.support_iSup,
    Closeds.coe_inf, Closeds.coe_iInf, (lagrangianIdeal k).range_subschemeι] <;>
    simp only [actualHyperplane]

/-- Over the original field, a nonzero polynomial in the 42 coefficients cuts out a
basic open on which three hyperplanes meet the actual primitive Lagrangian Grassmannian. -/
theorem general_triple_meets (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (large : (↑(3 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (lagrangianIdeal k).subscheme) :
    ∃ P : Coeff k, P ≠ 0 ∧ ∀ a : Index → k, eval a P ≠ 0 →
      Nonempty (sectionIdeal k (formsOfCoefficients a)).subscheme := by
  let T := AlgebraicGeometry.Proj (polyGrading k 13)
  let j := (lagrangianIdeal k).subschemeι
  let W : Set T := Set.range j
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 13
  letI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 13)
  letI : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace (projToSpecCoeff k 13)
  letI : IsNoetherian T := {}
  have closed : IsClosed W := (lagrangianIdeal k).subschemeι.isClosedEmbedding.isClosed_range
  have cons : Topology.IsConstructible W :=
    Topology.isConstructible_compl.mp ((NoetherianSpace.isCompact _).isConstructible closed.isOpen_compl)
  have dimW : (↑(3 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim W :=
    large.trans_eq ((lagrangianIdeal k).subschemeι.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _)
  obtain ⟨P, nz, hP⟩ := exists_polynomial_inter_hyperplanes (fun _ : Unit => W) (fun _ => cons) 3
  refine ⟨P, nz, fun a ev => ?_⟩
  obtain ⟨z, hz⟩ := ((hP (fun i j => a (i,j)) ev ()).2 dimW).1
  have hz' : z ∈ ((sectionIdeal k (formsOfCoefficients a)).support : Set _) :=
    (Set.ext_iff.mp (support_intersection (formsOfCoefficients a)) z).mpr hz
  obtain ⟨w, _⟩ :=
    (Set.ext_iff.mp (sectionIdeal k (formsOfCoefficients a)).range_subschemeι z).mpr hz'
  exact ⟨w⟩

end
end FanoThreefolds.PanelE.GenusNine.Existence

