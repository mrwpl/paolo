import FanoThreefolds.APIGenusEightConstructionUnit13
import StacksFrontier.AlgebraicGeometry.AffineDifferentials.Basic
import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Surjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms
import StacksFrontier.AlgebraicGeometry.AffineExteriorPowerCompare.AffineOpen
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open AlgebraicGeometry CategoryTheory Opposite
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_wedge)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

/-- Testing an affine volume form against three derivations of the actual
chart algebra gives a linear functional with the prescribed determinant. -/
theorem volume_test {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U)
    {V : S.Opens} (hV : IsAffineOpen V) (h : U ≤ f ⁻¹ᵁ V)
    (x : Fin 3 → Γ(X,U)) (D : letI := (f.appLE V U h).hom.toAlgebra;
      Fin 3 → Derivation Γ(S,V) Γ(X,U) Γ(X,U)) :
    ∃ L : Γ(Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials f) 3,U) →ₗ[Γ(X,U)] Γ(X,U),
      L (topForm f x) = (Matrix.of fun i j => D j (x i)).det := by
  letI := (f.appLE V U h).hom.toAlgebra
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials f
  letI := Stacks.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections f hU h hV
  letI : Module Γ(X,U) ((Scheme.Hom.relativeDifferentials f).val.obj (op U)) :=
    ((Scheme.Hom.relativeDifferentials f).val.obj (op U)).isModule
  let g := asIso (Stacks.AlgebraicGeometry.AffineDifferentials.kaehlerToSections f V U h)
  let t : Γ(Scheme.Hom.relativeDifferentials f,U) →ₗ[Γ(X,U)] (Fin 3 → Γ(X,U)) :=
    LinearMap.pi fun i => (D i).liftKaehlerDifferential.comp g.toLinearEquiv.symm.toLinearMap
  have value (a : Γ(X,U)) (j : Fin 3) :
      t ((Scheme.Hom.universalRelativeDerivation f).d a) j = D j a := by
    have cmp : g.toLinearEquiv (KaehlerDifferential.D Γ(S,V) Γ(X,U) a) =
        (Scheme.Hom.universalRelativeDerivation f).d a :=
      Stacks.AlgebraicGeometry.AffineDifferentials.kaehlerToSections_d f V U h a
    change (D j).liftKaehlerDifferential
      (g.toLinearEquiv.symm ((Scheme.Hom.universalRelativeDerivation f).d a)) = _
    have back : g.toLinearEquiv.symm ((Scheme.Hom.universalRelativeDerivation f).d a) =
        KaehlerDifferential.D Γ(S,V) Γ(X,U) a :=
      (congrArg g.toLinearEquiv.symm cmp.symm).trans (g.toLinearEquiv.symm_apply_apply _)
    exact (congrArg (D j).liftKaehlerDifferential back).trans
      (Derivation.liftKaehlerDifferential_comp_D (D j) a)
  let alt := Matrix.detRowAlternating.compLinearMap t
  let E := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials f)
    hU (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 3
  refine ⟨(exteriorPower.alternatingMapLinearEquiv alt).comp E.hom.hom,?_⟩
  rw [LinearMap.comp_apply,topForm_wedge]
  let v : Fin 3 → Γ(Scheme.Hom.relativeDifferentials f,U) :=
    fun i => (Scheme.Hom.universalRelativeDerivation f).d (x i)
  refine (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti alt v).trans ?_
  refine (AlternatingMap.compLinearMap_apply Matrix.detRowAlternating t v).trans ?_
  unfold Matrix.det
  apply congrArg Matrix.detRowAlternating
  funext i j
  exact value (x i) j

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
