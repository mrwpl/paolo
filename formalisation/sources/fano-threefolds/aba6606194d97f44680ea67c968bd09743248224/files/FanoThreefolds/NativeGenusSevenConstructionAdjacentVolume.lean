import FanoThreefolds.NativeGenusSevenConstructionAdjacentDerivative
import FanoThreefolds.NativeGenusSevenConstructionAdjacentDeterminant
import FanoThreefolds.APIGenusEightConstructionUnit13

open AlgebraicGeometry CategoryTheory Opposite
namespace FanoThreefolds.PanelE.GenusSeven.Adjacent
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_wedge)

/-- The actual exterior product of ten relative differentials transforms with
the eighth power of the reciprocal pivot in the adjacent half-spin charts. -/
theorem volume {X S : Scheme} (s : X ⟶ S) {U : X.Opens} (ha : IsAffineOpen U)
    (x : Fin 10 → Γ(X,U)) (z : Γ(X,U)) (inv : z*x 0=1) :
    topForm s (exchange x z) = z^8 • topForm s x := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  let e := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s)
    ha (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 10
  apply e.toLinearEquiv.injective
  rw [map_smul]
  change e.hom.hom _ = _ • e.hom.hom _
  rw [topForm_wedge,topForm_wedge]
  let V := (⊤ : S.Opens)
  let r := s.appLE V U le_top
  letI := r.hom.toAlgebra
  letI := Module.compHom (Γ(Scheme.Hom.relativeDifferentials s,U)) r.hom
  let D : Derivation Γ(S,V) Γ(X,U) (Γ(Scheme.Hom.relativeDifferentials s,U)) :=
    Stacks.AlgebraicGeometry.AffineDifferentials.sectionsDerivation s V U le_top
  let a := exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 10
  change a (fun i => D (exchange x z i)) = z^8 • a (fun i => D (x i))
  simp_rw [derivative D x z inv]
  rw [PanelB.alternating_matrix_rows,determinant]

end FanoThreefolds.PanelE.GenusSeven.Adjacent
