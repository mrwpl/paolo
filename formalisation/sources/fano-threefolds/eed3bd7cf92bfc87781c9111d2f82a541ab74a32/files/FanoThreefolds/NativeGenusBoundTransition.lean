import FanoThreefolds.NativeGenusBoundDualFrame
import FanoThreefolds.NativeGenusBoundLineCharts
import FanoThreefolds.NativeGenusBoundJacobian
import FanoThreefolds.NativeGenusNineConstructionTwistFrames
import FanoThreefolds.DoubleSolidConstructionRatios

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelE.GenusNine.Adjacent (pulledTwist twistBasis twist_transition ratioUnit ratioUnit_val)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (frameScale frameValue)

universe u
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (a b : Fin (n+1))

private theorem frame_restrict {M N : Y.Modules} (e : M ≅ N)
    {U W : Y.Opens} (h : W ≤ U) (m : Γ(M,U)) :
    e.hom.app W (M.presheaf.map (homOfLE h).op m) =
      N.presheaf.map (homOfLE h).op (e.hom.app U m) :=
  PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op m

/-- The actual frame from the second coordinate equals the first frame
times the ratio of the two coordinates on the overlap. -/
theorem frames_from_twist (N : Y.Modules) (e : pulledTwist j 1 ≅ N) :
    let U := subschemeChart j a
    let V := subschemeChart j b
    let W := intersectChart j a b
    ∃ (f : Γ(N,U)) (g : Γ(N,V)) (h : Γ(N,W)),
      (Function.Bijective fun c : Γ(Y,U) => c • f) ∧
      (Function.Bijective fun c : Γ(Y,V) => c • g) ∧
      (Function.Bijective fun c : Γ(Y,W) => c • h) ∧
      N.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op f = h ∧
      N.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op g =
        leftRes j a b (coordRatio j a b) • h := by
  intro U V W
  let T := pulledTwist j 1
  let l : W ≤ U := inf_le_left
  let r : W ≤ V := inf_le_right
  let f := frameValue T U (twistBasis j 1 a)
  let g := frameValue T V (twistBasis j 1 b)
  let h := T.presheaf.map (homOfLE l).op f
  let q := T.presheaf.map (homOfLE r).op g
  have eq : h = ((ratioUnit j a b)^ (1 : ℤ)).val • q := twist_transition j a b 1
  rw [zpow_one,ratioUnit_val] at eq
  have inverse : leftRes j a b (coordRatio j a b) * rightRes j a b (coordRatio j b a) = 1 :=
    (mul_comm _ _).trans ((ratio_transition j a b a).trans
      ((congrArg (leftRes j a b) (normalized_self j a)).trans (map_one _)))
  have other : q = leftRes j a b (coordRatio j a b) • h := by
    rw [eq,← mul_smul,inverse,one_smul]
  refine ⟨e.hom.app U f,e.hom.app V g,e.hom.app W h,
    doubleSolid_frame_iso e U f (frameScale T U (twistBasis j 1 a)),
    doubleSolid_frame_iso e V g (frameScale T V (twistBasis j 1 b)),
    doubleSolid_frame_iso e W h ((twistBasis j 1 a).property W l),
    (frame_restrict e l f).symm,?_⟩
  exact (frame_restrict e r g).symm.trans
    ((congrArg (e.hom.app W) other).trans (e.hom.app_smul _ h))

private theorem frame_multiple {R M L : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup L] [Module R L] (e : M ≃ₗ[R] Module.Dual R L)
    {m z : M} {c : R} (eq : m = c • z) (w : L) :
    c * e z w = e m w := by
  rw [eq,map_smul,LinearMap.smul_apply,smul_eq_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 550000 in
/-- The canonical three-form coordinates on the two genuine affine
charts have the transition needed for the reciprocal Jacobian test. -/
theorem volume_coordinates [IsClosedImmersion j]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (e : pulledTwist j 1 ≅ sheafDual (canonicalBundle s)) :
    let U := subschemeChart j a
    let V := subschemeChart j b
    let W := intersectChart j a b
    letI : Algebra k Γ(Y,U) := (openCoeffHom s U).hom.toAlgebra
    letI : Algebra k Γ(Y,V) := (openCoeffHom s V).hom.toAlgebra
    letI : Algebra k Γ(Y,W) := (openCoeffHom s W).hom.toAlgebra
    ∃ (F : Module.Dual Γ(Y,U) (threeForms k Γ(Y,U)))
      (G : Module.Dual Γ(Y,V) (threeForms k Γ(Y,V)))
      (H : Module.Dual Γ(Y,W) (threeForms k Γ(Y,W))),
      Function.Bijective F ∧ Function.Bijective G ∧ Function.Bijective H ∧
      (∀ x : Fin 3 → Γ(Y,U),
        H (differentials k (leftRes j a b ∘ x)) = leftRes j a b (F (differentials k x))) ∧
      (∀ y : Fin 3 → Γ(Y,V), leftRes j a b (coordRatio j a b) *
        H (differentials k (rightRes j a b ∘ y)) = rightRes j a b (G (differentials k y))) := by
  intro U V W
  letI : Algebra k Γ(Y,U) := (openCoeffHom s U).hom.toAlgebra
  letI : Algebra k Γ(Y,V) := (openCoeffHom s V).hom.toAlgebra
  letI : Algebra k Γ(Y,W) := (openCoeffHom s W).hom.toAlgebra
  have hu : IsAffineOpen U := isAffineOpen_subschemeChart j a
  have hv : IsAffineOpen V := isAffineOpen_subschemeChart j b
  have hw : IsAffineOpen W := projective_overlap_affine j a b
  let N := sheafDual (canonicalBundle s)
  obtain ⟨f,g,h,hf,hg,hh,l,r⟩ := frames_from_twist j a b N e
  refine ⟨actualDualCoordinates s U hu f,actualDualCoordinates s V hv g,
    actualDualCoordinates s W hw h, volume_frame s dim U hu f hf,
    volume_frame s dim V hv g hg,volume_frame s dim W hw h hh,?_,?_⟩
  · intro x
    exact (congrArg (fun m : Γ(N,W) =>
      actualDualCoordinates s W hw m (differentials k (leftRes j a b ∘ x))) l.symm).trans
        (actualDualCoordinates_restrict_d s hu hw inf_le_left f x)
  · intro y
    exact (frame_multiple (actualDualCoordinates s W hw) r
      (differentials k (rightRes j a b ∘ y))).trans
        (actualDualCoordinates_restrict_d s hv hw inf_le_right g y)

end
end FanoThreefolds.PanelE.GenusBound.GenericLine
