import FanoThreefolds.NativeGenusBoundProductFibre
import FanoThreefolds.PanelGProjectiveSpaceGeometry
import FanoThreefolds.PanelGRegularCutNumerics
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.DegreeBound
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Product

/-! The actual projective-line factor supplies a Cartier fibre of degree one.
For the product with a smooth polarized conic we obtain the intersection
matrix and both restriction costs on the original field. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.Picard (schemePullbackClassHom)
open DelPezzo (IsSmoothProjectiveIntegralSurface)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {T P S : Scheme.{u}}

/-- Projectivity over the original field for a polynomial-Proj embedding. -/
theorem polynomial_variety {n : ℕ} [IsIntegral T]
    (i : T ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i] :
    IsProjectiveVariety k (i ≫ projToSpecCoeff k n) := by
  let q := projToSpecCoeff k n
  let e := (polynomialComparison k n).iso
  letI : IsProper q := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k n
  letI : IsProper (i ≫ q) := inferInstance
  letI : IsVariety k (i ≫ q) := {}
  have tri : e.hom ≫ q = (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k n).toBase
  have w : e.inv ≫ (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)) = q :=
    (congrArg (e.inv ≫ ·) tri.symm).trans (e.inv_hom_id_assoc q)
  exact (isProjectiveVariety_iff k (i ≫ q)).2
    ⟨inferInstance,⟨n,i ≫ e.inv,inferInstance,(Category.assoc _ _ _).trans (congrArg (i ≫ ·) w)⟩⟩

theorem product_surface [IsAlgClosed k]
    (t : T ⟶ Spec (.of k)) [vt : IsProjectiveVariety k t] [Smooth t]
    (dt : topologicalKrullDim T = 1)
    (q : P ⟶ Spec (.of k)) [vq : IsProjectiveVariety k q] [Smooth q]
    (dq : topologicalKrullDim P = 1)
    (p : S ⟶ T) (r : S ⟶ P) (sq : IsPullback p r t q) :
    IsSmoothProjectiveIntegralSurface (p ≫ t) := by
  letI : IsVariety k t := vt.toIsVariety
  letI : IsVariety k q := vq.toIsVariety
  obtain ⟨v,d⟩ := isVariety_and_topologicalKrullDim_pullback k t q
  let e := sq.isoPullback
  let W : Scheme.{u} := pullback t q
  letI : IsIntegral W := v.toIsIntegral
  letI : Nonempty S := ⟨e.inv (genericPoint W)⟩
  letI : IsIntegral S := isIntegral_of_isOpenImmersion e.hom
  letI : Smooth p := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) sq.flip inferInstance
  have proj : IsProjective (p ≫ t) :=
    IsProjective.comp (IsProjective.of_isPullback sq ((isProjectiveVariety_iff_isProjective k q).mp vq))
      ((isProjectiveVariety_iff_isProjective k t).mp vt)
  letI : IsProper (p ≫ t) := proj.isProper
  letI : IsVariety k (p ≫ t) := {
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := p ≫ t)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := p ≫ t)
    toQuasiCompact := ⟨fun _ _ hU => (p ≫ t).isProperMap.isCompact_preimage hU⟩ }
  refine ⟨(isProjectiveVariety_iff_isProjective k _).mpr proj, inferInstance, ?_⟩
  refine (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans (d.trans ?_)
  rw [dt,dq]
  norm_num

theorem line_degree (k : Type u) [Field k] :
    let d : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 1)) = 1 :=
      PanelG.RegularCut.polynomialProj_dimension k 1
    invertibleCurveDegree k (projToSpecCoeff k 1) d.le (twistingSheaf (polyGrading k 1) 1) = 1 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let q := projToSpecCoeff k 1
  let L : P.Modules := twistingSheaf (polyGrading k 1) 1
  have d : topologicalKrullDim P = 1 := PanelG.RegularCut.polynomialProj_dimension k 1
  have m := intersectionNumber_one_eq_invertibleCurveDegree k q (𝟙 P) d.le L
  exact (invertibleCurveDegree_pullback_of_isIso (𝟙 P) q d.le d.le L).symm.trans
    (m.symm.trans (PanelG.RegularCut.polynomialProj_hyperplaneDegree k 1))

theorem first_ruling_sections [IsAlgClosed k] [IsIntegral T] [IsIntegral P]
    (s : S ⟶ Spec (.of k)) (surf : IsSmoothProjectiveIntegralSurface s)
    (t : T ⟶ Spec (.of k)) [IsProper t] [Smooth t] (dt : topologicalKrullDim T = 1)
    (q : P ⟶ Spec (.of k)) [IsProper q] (dq : topologicalKrullDim P = 1)
    (p : S ⟶ T) (r : S ⟶ P) (sq : IsPullback p r t q) (tri : p ≫ t = s)
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] (amp : Scheme.Modules.IsAmple T L)
    (M : P.Modules) [Stacks.Ample.IsInvertibleModule P M]
    (m : invertibleCurveDegree k q dq.le M = 1) (v : Γ(M,⊤)) (nz : v ≠ 0) :
    let B := DelPezzo.CubicPicard.form s surf
    let a := schemePullbackClassHom p (pointLineClass L)
    let b := schemePullbackClassHom r (pointLineClass M)
    B a a = 0 → B a b = 2 → sections s a ≤ 3 := by
  letI : IsIntegral S := surf.1.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s surf.1.isProjective
  let B := DelPezzo.CubicPicard.form s surf
  let a := schemePullbackClassHom p (pointLineClass L)
  let b := schemePullbackClassHom r (pointLineClass M)
  change B a a = 0 → B a b = 2 → sections s a ≤ 3
  intro aa ab
  obtain ⟨D,cart,cls,sec⟩ := product_section t q dq p r sq M m v nz
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := cart
  letI : IsIso (D.subschemeι ≫ p) := sec
  letI : Nonempty D.subscheme := ⟨inv (D.subschemeι ≫ p) (genericPoint T)⟩
  letI : IsIntegral D.subscheme := isIntegral_of_isOpenImmersion (D.subschemeι ≫ p)
  have dim : topologicalKrullDim D.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (D.subschemeι ≫ p).homeomorph.isHomeomorph).trans dt
  have ba : B b a = 2 := (DelPezzo.surfacePicardForm_comm s surf.2.2.le b a).trans ab
  have negative : B (a-b) a < 0 := by rw [map_sub,AddMonoidHom.sub_apply,aa,ba]; decide
  have empty : sections s (a-b) ≤ 0 :=
    no_sections_of_negative s surf.2.2 t p tri L amp (a-b) negative
  change Stacks.Divisors.picardClass D = b at cls
  have cut := subtract_curve s surf D dim a
    (show 0 ≤ B a (Stacks.Divisors.picardClass D) from by rw [cls,ab]; decide)
  change sections s a ≤ sections s (a-Stacks.Divisors.picardClass D) +
    (B a (Stacks.Divisors.picardClass D) + 1) at cut
  rw [cls,ab] at cut
  omega

/-- Both section bounds for an actual product with the polynomial projective line. -/
theorem line_product_invariants [IsAlgClosed k]
    (t : T ⟶ Spec (.of k)) [IsProper t] [vt : IsProjectiveVariety k t] [Smooth t]
    (dt : topologicalKrullDim T = 1)
    (p : S ⟶ T) (r : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (sq : IsPullback p r t (projToSpecCoeff k 1))
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] (amp : Scheme.Modules.IsAmple T L)
    (deg : invertibleCurveDegree k t dt.le L = 2) :
    ∃ surf : IsSmoothProjectiveIntegralSurface (p ≫ t),
      let B := DelPezzo.CubicPicard.form (p ≫ t) surf
      let a := schemePullbackClassHom p (pointLineClass L)
      let b := schemePullbackClassHom r
        (pointLineClass (X := AlgebraicGeometry.Proj (polyGrading k 1))
          (twistingSheaf (polyGrading k 1) 1))
      B a a = 0 ∧ B a b = 2 ∧ B b b = 0 ∧
        sections (p ≫ t) a ≤ 3 ∧ sections (p ≫ t) (a+b) ≤ 6 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let q := projToSpecCoeff k 1
  letI : IsProper q := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : IsIntegral T := vt.toIsVariety.toIsIntegral
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : Smooth q := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 1
  letI : IsProjectiveVariety k q := by
    simpa only [Category.id_comp] using polynomial_variety (k := k) (n := 1) (𝟙 P)
  have d : topologicalKrullDim P = 1 := PanelG.RegularCut.polynomialProj_dimension k 1
  have surf := product_surface t dt q d p r sq
  let M : P.Modules := twistingSheaf (polyGrading k 1) 1
  let F : polyGrading k 1 1 := ⟨MvPolynomial.X 0,MvPolynomial.isHomogeneous_X k 0⟩
  let v : Γ(M,⊤) := degreeSection (polyGrading k 1) 1 F
  have nz : v ≠ 0 := Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 1 1 F
    (MvPolynomial.X_ne_zero _)
  obtain ⟨aa,ab,bb,bound⟩ := product_rulings (p ≫ t) surf t dt q d p r sq rfl L amp deg M
    (line_degree k) v nz
  exact ⟨surf,aa,ab,bb,first_ruling_sections (p ≫ t) surf t dt q d p r sq rfl L amp M
    (line_degree k) v nz aa ab,bound⟩

end FanoThreefolds.PanelE.GenusBound.Conic
