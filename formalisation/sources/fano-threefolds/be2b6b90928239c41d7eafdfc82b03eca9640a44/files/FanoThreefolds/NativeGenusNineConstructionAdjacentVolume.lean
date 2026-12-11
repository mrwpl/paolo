import FanoThreefolds.NativeGenusNineConstructionPivotJacobian
import FanoThreefolds.APIGenusEightConstructionUnit13

open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace FanoThreefolds.PanelE.GenusNine.Adjacent

open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_wedge)

/-- The change of chart scales the actual wedge of the six relative
differentials by the fourth power of the inverse transition coordinate. -/
theorem volume {X S : Scheme.{u}} (s : X ⟶ S) {U : X.Opens} (aff : IsAffineOpen U)
    (x : Fin 6 → Γ(X,U)) (z : Γ(X,U)) (inv : z*x 0=1) :
    topForm s (exchange x z) = z^4 • topForm s x := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  let e := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s)
    aff (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 6
  apply e.toLinearEquiv.injective
  rw [map_smul]
  change e.hom.hom _ = _ • e.hom.hom _
  rw [topForm_wedge, topForm_wedge]
  let V := (⊤ : S.Opens)
  let r := s.appLE V U le_top
  letI := r.hom.toAlgebra
  letI := Module.compHom (Γ(Scheme.Hom.relativeDifferentials s,U)) r.hom
  let D : Derivation Γ(S,V) Γ(X,U) (Γ(Scheme.Hom.relativeDifferentials s,U)) :=
    Stacks.AlgebraicGeometry.AffineDifferentials.sectionsDerivation s V U le_top
  let alt := exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 6
  change alt (fun i => D (exchange x z i)) = z^4 • alt (fun i => D (x i))
  simp_rw [derivative D x z inv]
  rw [FanoThreefolds.PanelB.alternating_matrix_rows, determinant]

end FanoThreefolds.PanelE.GenusNine.Adjacent
