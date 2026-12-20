import FanoThreefolds.NativeGenusBoundScrollChart
import FanoThreefolds.NativeGenusBoundPointRestriction
import FanoThreefolds.PanelEResidualSmallAmpleHyperplaneCharts

/-! The two hyperplane systems on a conic times a projective line
supply all nine powers needed for the restriction of H − 2E. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.ProjectiveChart (subschemeChart)
open Stacks.ProjectiveFromSections (resO resM resT resM_smul resM_resT)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open Stacks.Picard (schemePullbackClassHom)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio)
open FanoThreefolds.PanelG.RegularCut (cutTwist)
open MMP.Threefold.Bridges (twistOne)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Products Point

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance scrollMonomialTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {S : Scheme.{u}} {n : ℕ}

private noncomputable def pivot (j : S ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (a : Fin (n+1)) {U : S.Opens} (h : U ≤ subschemeChart j a) :
    ScrollFrame U (smallAmpleHyperplane j) :=
  ⟨smallAmplePivotSection j a,h.trans (smallAmplePivot_open j a).le⟩

private theorem pivot_value (j : S ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (a b : Fin (n+1)) {U : S.Opens} (h : U ≤ subschemeChart j a)
    {q : S ⟶ Spec (.of k)} (c : ChartRead q U) :
    c.ev (resO h (coordRatio j a b)) ∈ LinearMap.range ((pivot j a h).read c) := by
  let L := smallAmpleHyperplane j
  let V := subschemeChart j a
  have lin : resT V (smallAmplePivotSection j b) =
      coordRatio j a b • resT V (smallAmplePivotSection j a) :=
    imageLinearForm_on_standardChart j a ⟨MvPolynomial.X b,X_mem_one k n b⟩
  have e := congrArg (fun x : Γ(L,V) => resM h x) lin
  change resM h (resT V (smallAmplePivotSection j b)) =
    resM h (coordRatio j a b • resT V (smallAmplePivotSection j a)) at e
  rw [resM_smul,resM_resT,resM_resT] at e
  exact ⟨smallAmplePivotSection j b,(pivot j a h).read_eq c _ e.symm⟩

private theorem second_power {P : Submodule k (Polynomial k)}
    (one : 1 ∈ P) (h : -1-Polynomial.X^2 ∈ P) : Polynomial.X^2 ∈ P := by
  have mem := P.sub_mem (P.neg_mem one) h
  rw [sub_sub_cancel] at mem
  exact mem

private theorem grid_full {V : Type v} [AddCommGroup V] [Module k V]
    (R : V →ₗ[k] Polynomial k) (dim : Module.finrank k V = 9)
    (inc : scrollSpace k 3 3 ≤ LinearMap.range R) : LinearMap.range R = scrollSpace k 3 3 := by
  letI : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank k V)
  refine (Submodule.eq_of_le_of_finrank_le inc (R.finrank_range_le.trans ?_)).symm
  exact dim.le.trans (scrollSpace_rank k 3 3 (by decide)).ge

noncomputable abbrev scrollBundle (p : S ⟶ (standard k).subscheme)
    (r : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) : S.Modules :=
  Scheme.Modules.tensorObj (smallAmpleHyperplane (p ≫ (standard k).subschemeι))
    (Scheme.Modules.tensorObj (smallAmpleHyperplane r) (smallAmpleHyperplane r))

theorem scrollBundle_class (p : S ⟶ (standard k).subscheme)
    (r : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) :
    pointLineClass (scrollBundle p r) =
      schemePullbackClassHom p (pointLineClass (cutTwist (standard k).subschemeι 1)) +
      (2 : ℤ) • schemePullbackClassHom r (pointLineClass (twistOne k 1)) := by
  let i := (standard k).subschemeι
  let M : S.Modules := smallAmpleHyperplane (p ≫ i)
  let N : S.Modules := smallAmpleHyperplane r
  let T : S.Modules := Scheme.Modules.tensorObj N N
  letI iM : Stacks.Ample.IsInvertibleModule S M :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule S (smallAmpleHyperplane (p ≫ i)))
  letI iN : Stacks.Ample.IsInvertibleModule S N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule S (smallAmpleHyperplane r))
  letI iT : Stacks.Ample.IsInvertibleModule S T :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule S (Scheme.Modules.tensorObj N N))
  have a : schemePullbackClassHom i (pointLineClass (twistOne k 2)) =
      pointLineClass (cutTwist i 1) :=
    DelPezzo.CubicPicard.pullbackClass_of_iso i (twistOne k 2) (cutTwist i 1) _ _ (Iso.refl _)
  have b : schemePullbackClassHom (p ≫ i) (pointLineClass (twistOne k 2)) =
      pointLineClass M :=
    DelPezzo.CubicPicard.pullbackClass_of_iso (p ≫ i) (twistOne k 2) M _ _ (Iso.refl _)
  have c : schemePullbackClassHom r (pointLineClass (twistOne k 1)) = pointLineClass N :=
    DelPezzo.CubicPicard.pullbackClass_of_iso r (twistOne k 1) N _ _ (Iso.refl _)
  have left : pointLineClass M = schemePullbackClassHom p (pointLineClass (cutTwist i 1)) :=
    b.symm.trans ((Point.pull_comp p i _).symm.trans (congrArg (schemePullbackClassHom p) a))
  have right : pointLineClass T =
      (2 : ℤ) • schemePullbackClassHom r (pointLineClass (twistOne k 1)) := by
    rw [two_zsmul,c]
    exact Stacks.SheafOfModules.picardClass_schemeTensor S N N iN iN
  exact (Stacks.SheafOfModules.picardClass_schemeTensor S M T iM iT).trans
    (congrArg₂ (· + ·) left right)

set_option maxHeartbeats 450000 in
theorem scroll_monomials (q : S ⟶ Spec (.of k))
    (p : S ⟶ (standard k).subscheme)
    (r : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (sq : IsPullback p r ((standard k).subschemeι ≫ projToSpecCoeff k 2) (projToSpecCoeff k 1))
    (face : q = p ≫ (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (dim : Module.finrank k (globalSectionsOverField k q (scrollBundle p r)) = 9) :
    let N := scrollBundle p r
    ∃ R : globalSectionsOverField k q N →ₗ[k] Polynomial k,
    ∃ T : globalSectionsOverField k q (N ⊗ N) →ₗ[k] Polynomial k,
      LinearMap.range R = scrollSpace k 3 3 ∧
      ∀ x y, T (productMap q N x y) = R x * R y := by
  subst q
  let j := p ≫ (standard k).subschemeι
  let U := subschemeChart j (1 : Fin 3) ⊓ subschemeChart r (0 : Fin 2)
  have h₁ : U ≤ subschemeChart j (1 : Fin 3) := inf_le_left
  have h₂ : U ≤ subschemeChart r (0 : Fin 2) := inf_le_right
  let s := pivot j 1 h₁
  let t := pivot r 0 h₂
  obtain ⟨c,e₀,e₂,e⟩ := scroll_chart p r sq
  have a := pivot_value j 1 0 h₁ c
  have b := pivot_value j 1 2 h₁ c
  have z := pivot_value r 0 1 h₂ c
  rw [e₀] at a
  rw [e₂] at b
  rw [e] at z
  let w := s.pair (t.pair t)
  exact ⟨w.read c,(w.pair w).read c,
    grid_full (w.read c) dim (s.grid t c b (second_power (s.one_mem c) a) z),
    w.read_square c⟩

end FanoThreefolds.PanelE.GenusBound.Conic
