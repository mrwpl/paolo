import FanoThreefolds.CubicProposal
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.IsomorphismInvariance
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra
universe u

namespace FanoThreefolds

/-- A closed immersion cutting out the section is isomorphic to its zero scheme over P⁴. -/
theorem exists_equationPresentation {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 3) (hJ : j.ker = cubicIdeal k F) :
    ∃ e : X ≅ (cubicIdeal k F).subscheme, e.hom ≫ (cubicIdeal k F).subschemeι = j := by
  let J := cubicIdeal k F
  have h : J.subschemeι.ker = j.ker := J.ker_subschemeι.trans hJ.symm
  let g := IsClosedImmersion.lift J.subschemeι j h.le
  letI : IsIso g := IsClosedImmersion.isIso_lift J.subschemeι j h
  exact ⟨asIso g, IsClosedImmersion.lift_fac _ _ _⟩

/-- Pullback of a Serre twist restricts along the specified embedding on the nose up to iso. -/
noncomputable def restrictedTwistOverIso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (e : X ≅ Y) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (triangle : e.hom ≫ i = j) (a : ℤ) :
    (Scheme.Modules.pullback e.hom).obj (restrictedTwist i a) ≅ restrictedTwist j a :=
  (Scheme.Modules.pullbackComp e.hom i).app (twistingSheaf _ a) ≪≫
    (Scheme.Modules.pullbackCongr triangle).app (twistingSheaf _ a)

/-- The canonical twist comparison transfers via the third exterior differential map. -/
noncomputable def canonicalTwistOverIso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (e : X ≅ Y) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (triangle : e.hom ≫ i = j)
    (w : canonicalBundle (i ≫ projToSpecCoeff k 4) ≅ restrictedTwist i (-2)) :
    canonicalBundle (j ≫ projToSpecCoeff k 4) ≅ restrictedTwist j (-2) := by
  let p := projToSpecCoeff k 4
  have sq : e.hom ≫ (i ≫ p) = (j ≫ p) ≫ 𝟙 _ := by rw [← Category.assoc, triangle, Category.comp_id]
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom (i ≫ p) (j ≫ p) (𝟙 _) sq 3
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale
    e.hom (i ≫ p) (j ≫ p) (𝟙 _) sq 3
  exact (asIso g).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso w ≪≫
    restrictedTwistOverIso e i j triangle (-2)

/-- Projectivity, integrality and dimension transfer along the given k-isomorphism. -/
theorem threefoldGeometryOverIso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (e : X ≅ Y) (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of k)) (h : e.hom ≫ t = s)
    (hv : IsProjectiveVariety k t) (hd : topologicalKrullDim Y = 3) :
    IsProjectiveVariety k s ∧ IsIntegral X ∧ topologicalKrullDim X = 3 := by
  subst s
  letI := hv.toIsVariety
  letI : IsIntegral X := IsIntegral.of_isIso e.inv
  letI : IsVariety k (e.hom ≫ t) := {}
  have hproj := (isProjectiveVariety_iff_isProjective k t).mp hv
  exact ⟨(isProjectiveVariety_iff_isProjective k _).mpr (IsProjective.comp_iso e hproj),
    inferInstance, (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans hd⟩

/-- Intersection of the restricted ambient hyperplane is invariant under an isomorphism of
closed presentations over P⁴. -/
theorem hyperplaneCubeOverIso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (e : X ≅ Y) (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (triangle : e.hom ≫ i = j)
    [IsProper (j ≫ projToSpecCoeff k 4)] [IsProper (i ≫ projToSpecCoeff k 4)] [IsIntegral X]
    (hx : topologicalKrullDim X = 3) (hy : topologicalKrullDim Y = 3)
    [Stacks.Ample.IsInvertibleModule X (restrictedTwist j 1)]
    [Stacks.Ample.IsInvertibleModule Y (restrictedTwist i 1)] :
    selfIntersectionNumber k (j ≫ projToSpecCoeff k 4) (𝟙 X) 3 hx.le (restrictedTwist j 1) =
      selfIntersectionNumber k (i ≫ projToSpecCoeff k 4) (𝟙 Y) 3 hy.le (restrictedTwist i 1) := by
  let s := j ≫ projToSpecCoeff k 4
  let t := i ≫ projToSpecCoeff k 4
  have structure_eq : e.hom ≫ t = s := by simp only [s, t, ← Category.assoc, triangle]
  let N := restrictedTwist i 1
  let M := restrictedTwist j 1
  let pb := (Scheme.Modules.pullback e.hom).obj N
  letI : Stacks.Ample.IsInvertibleModule X pb := isInvertible_pullbackObj e.hom N
  have swap := intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 hx.le
    (fun _ => M) (fun _ => pb) (fun _ => ⟨(restrictedTwistOverIso e i j triangle 1).symm⟩)
  exact swap.trans (intersectionNumber_pullback_of_isIso k s t e.hom structure_eq 3 hx hy.le (fun _ => N))

end FanoThreefolds
