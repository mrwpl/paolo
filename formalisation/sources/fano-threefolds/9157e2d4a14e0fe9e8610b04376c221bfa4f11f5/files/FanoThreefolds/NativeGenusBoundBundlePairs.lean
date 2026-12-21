import FanoThreefolds.NativeGenusBoundBundleRows
import FanoThreefolds.NativeGenusBoundSurfaceContraction
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.SurfaceEulerCharacteristic

/-! The intersection form on a ruled surface from its three direct images.
Both self-intersections and the mixed product are computed over the
specified field. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.ProjectionFormula (tensorRightInvertible)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.CurveEulerBridge (isCoherent_unit isCoherent_of_isFiniteLocallyFreeOfRank)
open DelPezzo (surfacePicardForm surfacePicardForm_comm surfacePicardForm_picardClass)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Ruling

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {S C : Scheme.{u}}

private theorem pair_euler (s : S ⟶ Spec (.of k)) [IsProper s]
    (d : topologicalKrullDim S ≤ 2) (L M : S.Modules)
    [Stacks.Ample.IsInvertibleModule S L] [Stacks.Ample.IsInvertibleModule S M]
    [L.IsCoherent] [M.IsCoherent] [(functions S).IsCoherent]
    [((tensorRightInvertible S M).obj L).IsCoherent] :
    surfacePicardForm s d (pointLineClass L) (pointLineClass M) =
      eulerCharacteristic k s ((tensorRightInvertible S M).obj L) -
        eulerCharacteristic k s L - eulerCharacteristic k s M +
        eulerCharacteristic k s (functions S) := by
  letI := DelPezzo.invertible_pair L M
  exact (surfacePicardForm_picardClass s d L M).trans
    (intersectionNumber_two_eq_eulerCharacteristic k s d ![L,M])

private theorem inverse_class (T N : S.Modules)
    [a : Stacks.Ample.IsInvertibleModule S T] [b : Stacks.Ample.IsInvertibleModule S N]
    (ev : (tensorRightInvertible S N).obj T ≅ functions S) :
    pointLineClass N = -pointLineClass T := by
  have h : pointLineClass T + pointLineClass N = 0 :=
    (Stacks.SheafOfModules.picardClass_schemeTensor S T N
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 a)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 b)).symm.trans
      ((S.picardClass_eq_zero_iff _ _).2 ⟨ev⟩)
  exact eq_neg_of_add_eq_zero_right h

private theorem coherent_product (s : S ⟶ Spec (.of k)) [IsProper s]
    (T N : S.Modules) [a : Stacks.Ample.IsInvertibleModule S T]
    [b : Stacks.Ample.IsInvertibleModule S N] :
    ((tensorRightInvertible S N).obj T).IsCoherent := by
  letI : Stacks.Ample.IsInvertibleModule S ((tensorRightInvertible S N).obj T) :=
    (Stacks.SheafOfModules.isInvertible_schemeTensor S T N
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 a)
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 b)).toAlgebraicGeometry
  exact SheafOfModules.isCoherent_of_isInvertible k s ((tensorRightInvertible S N).obj T)

variable (t : C ⟶ Spec (.of k)) [IsProper t]
    (p : S ⟶ C) [IsProper (p ≫ t)] (d : topologicalKrullDim S = 2)
    (c : topologicalKrullDim C = 1)

set_option maxHeartbeats 400000 in
private theorem taut_pair (V : C.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} V 2]
    (T N : S.Modules) [Stacks.Ample.IsInvertibleModule S T] [Stacks.Ample.IsInvertibleModule S N]
    (ev : (tensorRightInvertible S N).obj T ≅ functions S)
    (base : DirectOnly p (functions S) (functions C))
    (pos : DirectOnly p T V) (neg : Vanishes p N) :
    surfacePicardForm (p ≫ t) d.le (pointLineClass T) (pointLineClass N) =
      -curveDegree k t c.le V 2 := by
  let s := p ≫ t
  letI : T.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s T
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s N
  letI : (functions S).IsCoherent := isCoherent_unit k s
  letI : (functions C).IsCoherent := isCoherent_unit k t
  letI := coherent_product s T N
  letI : V.IsCoherent := isCoherent_of_isFiniteLocallyFreeOfRank k t V 2
  refine (pair_euler s d.le T N).trans ?_
  have prod : eulerCharacteristic k s ((tensorRightInvertible S N).obj T) =
      eulerCharacteristic k t (functions C) := (eulerCharacteristic_eq_of_iso k s ev).trans (base.euler t)
  have deg : curveDegree k t c.le V 2 = eulerCharacteristic k t V -
      (2 : ℤ) * eulerCharacteristic k t (functions C) :=
    curveDegree_eq_eulerCharacteristic_sub k t c.le V 2
  have g : eulerCharacteristic k s T = eulerCharacteristic k t V := pos.euler t
  have h : eulerCharacteristic k s N = 0 := neg.euler t
  have o : eulerCharacteristic k s (functions S) = eulerCharacteristic k t (functions C) := base.euler t
  rw [prod,g,h,o,deg]
  ring

set_option maxHeartbeats 400000 in
private theorem pull_pair (L : C.Modules) [iL : Stacks.Ample.IsInvertibleModule C L]
    (N : S.Modules) [Stacks.Ample.IsInvertibleModule S N]
    (base : DirectOnly p (functions S) (functions C)) (neg : Vanishes p N) :
    surfacePicardForm (p ≫ t) d.le (schemePullbackClassHom p (pointLineClass L)) (pointLineClass N) =
      -invertibleCurveDegree k t c.le L := by
  let s := p ≫ t
  let M := (Scheme.Modules.pullback p).obj L
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 iL
  letI : Stacks.Ample.IsInvertibleModule S M := isInvertible_pullbackObj p L
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s N
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k t L
  letI : (functions S).IsCoherent := isCoherent_unit k s
  letI : (functions C).IsCoherent := isCoherent_unit k t
  letI := coherent_product s N M
  have eq : schemePullbackClassHom p (pointLineClass L) = pointLineClass M :=
    DelPezzo.CubicPicard.pullbackClass_of_iso p L M _ _ (Iso.refl _)
  rw [eq]
  refine (surfacePicardForm_comm s d.le _ _).trans ((pair_euler s d.le N M).trans ?_)
  have prod : eulerCharacteristic k s ((tensorRightInvertible S M).obj N) = 0 :=
    (neg.twist L).euler t
  have deg : invertibleCurveDegree k t c.le L =
      eulerCharacteristic k t L - eulerCharacteristic k t (functions C) :=
    invertibleCurveDegree_eq_eulerCharacteristic_sub k t c.le L
  have g : eulerCharacteristic k s M = eulerCharacteristic k t L := (pullback_direct base L).euler t
  have h : eulerCharacteristic k s N = 0 := neg.euler t
  have o : eulerCharacteristic k s (functions S) = eulerCharacteristic k t (functions C) := base.euler t
  rw [prod,g,h,o,deg]
  ring

/-- With z the class of the inverse tautological sheaf and x the
pullback of L, the entries are 0, −deg L and deg V. -/
theorem BundleRows.pairs [IsIntegral S] {V : C.Modules}
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} V 2]
    {T : S.Modules} (h : BundleRows p V T)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L] :
    letI := h.1.toAlgebraicGeometry
    let B := surfacePicardForm (p ≫ t) d.le
    let x := schemePullbackClassHom p (pointLineClass L)
    let z := -pointLineClass T
    B x x = 0 ∧ B x z = -invertibleCurveDegree k t c.le L ∧ B z z = curveDegree k t c.le V 2 := by
  obtain ⟨iT,base,pos,N,iN,⟨ev⟩,neg⟩ := h
  letI : Stacks.Ample.IsInvertibleModule S T := iT.toAlgebraicGeometry
  letI : Stacks.Ample.IsInvertibleModule S N := iN.toAlgebraicGeometry
  have small : topologicalKrullDim p.image < 2 := by
    have bound := topologicalKrullDim_le_of_subset (Set.subset_univ (Set.range p.imageι.base))
    rw [topologicalKrullDim_range_eq p.imageι,topologicalKrullDim_univ,c] at bound
    exact lt_of_le_of_lt bound (by norm_num)
  let B : S.picardGroup →+ S.picardGroup →+ ℤ := surfacePicardForm.{u} (p ≫ t) d.le
  let a := pointLineClass T
  let b := pointLineClass N
  have eq : b = -a := inverse_class T N ev
  have mul : B a b = -curveDegree k t c.le V 2 := taut_pair t p d c V T N ev base pos neg
  have sq : B (-a) (-a) = curveDegree k t c.le V 2 := by
    have step : B (-a) b = curveDegree k t c.le V 2 := by
      rw [map_neg B,AddMonoidHom.neg_apply,mul,neg_neg]
    exact (congrArg (B (-a)) eq.symm).trans step
  have mixed := congrArg (B (schemePullbackClassHom p (pointLineClass L))) eq.symm
  exact ⟨Point.square_zero_of_image_small (p ≫ t) d t p rfl L small,
    mixed.trans (pull_pair t p d c L N base neg),sq⟩

end FanoThreefolds.PanelE.GenusBound.Ruling
