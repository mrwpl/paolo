import FanoThreefolds.NativeGenusNineConstructionSliceSmooth
import FanoThreefolds.NativeGenusNineConstructionCoordinateInclusion
import FanoThreefolds.APIGenusEightConstructionUnit45

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (power)
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  FanoThreefolds.PanelE.API20261208.GenusEight.Frame.ambientInv MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k] [CharZero k]

theorem degree_of_slice (dim : topologicalKrullDim (sliceScheme k) ≤ (0 : ℕ)) :
    power (inclusion k ≫ LinearAmbient.inclusion k) 0 dim = 16 := by
  let i := inclusion k ≫ LinearAmbient.inclusion k
  have tr : i ≫ projToSpecCoeff k 14 = base k := by
    rw [show i = inclusion k ≫ LinearAmbient.inclusion k from rfl,Category.assoc,LinearAmbient.inclusion_over]
  refine (intersectionNumber_zero_eq_finrank_globalSections k (projToSpecCoeff k 14) i dim
    (fun _ => twistingSheaf (polyGrading k 14) 1)).trans ?_
  let κ : k →+* Γ(sliceScheme k,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ projToSpecCoeff k 14).appTop).hom
  letI : Algebra k Γ(sliceScheme k,⊤) := κ.toAlgebra
  change (Module.finrank k Γ(sliceScheme k,⊤) : ℤ) = 16
  obtain ⟨e,h⟩ := global_section_algebra k
  let a : SliceAlgebra k ≃ₐ[k] Γ(sliceScheme k,⊤) :=
    { __ := e, commutes' := fun x => (h x).trans (by change baseRing k x = κ x; simp only [κ,tr,baseRing]) }
  exact_mod_cast a.toLinearEquiv.finrank_eq.symm.trans (slice_rank k)

end FanoThreefolds.PanelE.GenusNine.TestSlice
