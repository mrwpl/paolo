import FanoThreefolds.NativeGenusNineConstructionVolumeFrames
import FanoThreefolds.APIGenusEightConstructionUnit17

open AlgebraicGeometry CategoryTheory MvPolynomial Opposite Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf val_chartFraction_apply)
open Stacks.SheafOfModules
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (frameScale frameValue)
open FanoThreefolds.PanelB (resRing)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Adjacent
open Transversal
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

section Projective
variable {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (i : Z ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (a b : Fin (n+1))
noncomputable abbrev projOpen (a : Fin (n+1)) := Proj.basicOpen (polyGrading k n) (X a)
noncomputable abbrev commonOpen := projOpen (k := k) a ⊓ projOpen (k := k) b
noncomputable def ratioUnit : Γ(Z,PointProjAtlas.intersectChart i a b)ˣ :=
  Units.map (i.app (commonOpen (k := k) a b)).hom.toMonoidHom (Stacks.PicardUFD.overlapRatioUnit k 1 a b)

theorem ratioUnit_val : (ratioUnit i a b).val = PointProjAtlas.rightRes i a b (PointProjAtlas.coordRatio i b a) := by
  let G := polyGrading k n
  let V := commonOpen (k := k) a b
  let r := sectionsChartEquiv k b (dehomCoeff k b (X a))
  have res : PointProjAtlas.rightRes i a b (PointProjAtlas.coordRatio i b a) =
      (i.app V).hom (resRing (show V ≤ projOpen (k := k) b from inf_le_right) r) :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (i.naturality (homOfLE (show V ≤ projOpen (k := k) b from inf_le_right)).op)) r).symm
  refine Eq.trans ?_ res.symm
  apply congrArg (i.app V).hom
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective _
  let y : projOpen (k := k) b := ⟨x.1,x.2.2⟩
  change (Stacks.PicardUFD.ratioFun k 1 a b inf_le_left inf_le_right x).val = (r.1 y).val
  have ha : X a ∈ G (1 • 1) := by simpa only [one_smul] using X_mem_degree_one k a
  have localValue := congrArg (fun t : Γ(AlgebraicGeometry.Proj G,projOpen (k := k) b) => (t.1 y).val)
    (sectionsChartEquiv_dehomCoeff k b 1 (X a) ha)
  have num := val_chartFraction_apply G (X_mem_degree_one k b) 1 ⟨X a,ha⟩ y
  refine Eq.trans ?_ (localValue.trans num).symm
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [show (1 : ℤ).toNat = 1 from rfl, show (-1 : ℤ).toNat = 0 from rfl,
    pow_one, pow_zero, mul_one, one_mul]

noncomputable abbrev pulledTwist (d : ℤ) := (Scheme.Modules.pullback i).obj (twistingSheaf (polyGrading k n) d)
noncomputable def twistBasis (d : ℤ) (t : Fin (n+1)) :
    GeneratorSections Z.toRingedSpace (pulledTwist i d) (subschemeChart i t) :=
  pullbackGenerator i _ (Stacks.PicardUFD.isInvertible_twistingSheaf k n d)
    (projOpen (k := k) t) (Stacks.PicardUFD.twistChartGenerator k d t)

theorem twist_transition (d : ℤ) :
    let T := pulledTwist i d
    let left := generatorRestrict T (show PointProjAtlas.intersectChart i a b ≤ subschemeChart i a from inf_le_left)
      (twistBasis i d a)
    let right := generatorRestrict T (show PointProjAtlas.intersectChart i a b ≤ subschemeChart i b from inf_le_right)
      (twistBasis i d b)
    frameValue T _ left = ((ratioUnit i a b)^d).val • frameValue T _ right := by
  intro T left right
  let A := twistingSheaf (polyGrading k n) d
  let invA := Stacks.PicardUFD.isInvertible_twistingSheaf k n d
  let V := commonOpen (k := k) a b
  let u := Stacks.PicardUFD.twistChartGenerator k d a
  let v := Stacks.PicardUFD.twistChartGenerator k d b
  let u' := generatorRestrict A (show V ≤ projOpen (k := k) a from inf_le_left) u
  let v' := generatorRestrict A (show V ≤ projOpen (k := k) b from inf_le_right) v
  let φ := Units.map (i.app V).hom.toMonoidHom
  have lu : left = pullbackGenerator i A invA V u' :=
    pullbackGenerator_restrict i A invA (show V ≤ projOpen (k := k) a from inf_le_left) u
  have rv : right = pullbackGenerator i A invA V v' :=
    pullbackGenerator_restrict i A invA (show V ≤ projOpen (k := k) b from inf_le_right) v
  have old : generatorRatioUnit A V v' u' = (Stacks.PicardUFD.overlapRatioUnit k 1 a b)^d :=
    (Stacks.PicardUFD.generatorRatioUnit_twistChartGenerator k d a b).trans
      ((Stacks.PicardUFD.overlapRatioUnit_eq k d a b).symm.trans (Stacks.PicardUFD.overlapRatioUnit_zpow (R := k) d a b))
  have ratio : generatorRatioUnit T _ right left = (ratioUnit i a b)^d :=
    (congrArg₂ (generatorRatioUnit T _) rv lu).trans ((generatorRatioUnit_pullbackGenerator i A invA V v' u').trans
      ((congrArg φ old).trans (map_zpow φ _ d)))
  exact (generatorRatio_spec T _ right left).trans (congrArg (fun c : Γ(Z,PointProjAtlas.intersectChart i a b) =>
    c • frameValue T _ right) ((generatorRatioUnit_val T _ right left).symm.trans (congrArg Units.val ratio)))
end Projective

end FanoThreefolds.PanelE.GenusNine.Adjacent
