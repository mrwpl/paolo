import FanoThreefolds.NativeGenusSixConstructionOrdinaryPlane
import FanoThreefolds.NativeGenusSixConstructionIntersection
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelG.RegularCut (cutTwist)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

private noncomputable def projectedTwist {T : Scheme.{u}} (F : One k 10)
    (i : T ⟶ AlgebraicGeometry.Proj (polyGrading k 9))
    (j : T ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) (triangle : i ≫ graph F = j)
    (n : ℤ) : cutTwist j n ≅ cutTwist i n :=
  let O := twistingSheaf (polyGrading k 10) n
  (Scheme.Modules.pullbackCongr triangle.symm).app O ≪≫
    ((Scheme.Modules.pullbackComp i (graph F)).app O).symm ≪≫
    (Scheme.Modules.pullback i).mapIso (twistIso (graphRows (solvedForm F)) (graphRows_span _) n)

/-- The ideal of a section of the restricted O(2) on the actual residual plane. -/
noncomputable def residualQuadricZero
    (D : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData)
    (t : Γ(cutTwist D.subschemeι 2, ⊤)) : D.subscheme.IdealSheafData :=
  @AlgebraicGeometry.zeroScheme D.subscheme (cutTwist D.subschemeι 2)
    (@FanoThreefolds.recognitionDivisorInvertible _ _
      (PanelG.RegularCut.cutTwistInvertible D.subschemeι 2)) t

private theorem transportZero (L : Fin 3 → One k 10) (Q : QuadraticSection L)
    (D : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData)
    (e : D.subscheme ≅ (linearIdeal L).subscheme)
    (a : (Scheme.Modules.pullback e.hom).obj (RelativeQuadric.line (linearIdeal L).subschemeι) ≅
      cutTwist D.subschemeι 2) :
    (quadricIdeal L Q).comap e.hom = residualQuadricZero D
      (a.hom.app ⊤ (pullbackGlobalSections e.hom (RelativeQuadric.line (linearIdeal L).subschemeι) Q)) := by
  let M := RelativeQuadric.line (linearIdeal L).subschemeι
  let V := (linearIdeal L).subscheme
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible V.sheaf.obj V.ringCatSheaf.property M :=
    RelativeQuadric.lineInvertible (linearIdeal L).subschemeι
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible D.subscheme.sheaf.obj
      D.subscheme.ringCatSheaf.property ((Scheme.Modules.pullback e.hom).obj M) :=
    Stacks.Divisors.pullback_isInvertible e.hom M
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible D.subscheme.sheaf.obj
      D.subscheme.ringCatSheaf.property (cutTwist D.subschemeι 2) :=
    @FanoThreefolds.recognitionDivisorInvertible _ _ (PanelG.RegularCut.cutTwistInvertible D.subschemeι 2)
  exact (Stacks.Divisors.zeroScheme_pullback e.hom M Q).symm.trans
    (Stacks.Divisors.zeroScheme_congr_iso a (pullbackGlobalSections e.hom M Q)).symm

private theorem imageIdeal_on_plane {P : Scheme.{u}} (I : P.IdealSheafData)
    (Z : I.subscheme.IdealSheafData) :
    (Z.subschemeι ≫ I.subschemeι).ker.comap I.subschemeι = Z :=
  (AlgebraicGeometry.ker_comap_of_factorization (Z.subschemeι ≫ I.subschemeι) I.subschemeι
    Z.subschemeι rfl).trans Z.ker_subschemeι

/-- Restriction of the whole supplied intersection to the residual plane:
the Plücker ideal and the pulled-back relative quadric, scheme-theoretically. -/
theorem sectionIdeal_on_ordinary_plane (L : Fin 3 → One k 10) (Q : QuadraticSection L)
    (p : Fin 3) (e : (residualPlane L p).subscheme ≅ (linearIdeal L).subscheme)
    (triangle : e.hom ≫ (linearIdeal L).subschemeι = (residualPlane L p).subschemeι ≫ graph (L p)) :
    (sectionIdeal L Q).comap (e.hom ≫ (linearIdeal L).subschemeι) =
      (PanelB.pluckerIdeal k).comap (residualPlane L p).subschemeι ⊔ (quadricIdeal L Q).comap e.hom := by
  let I := linearIdeal L
  let D := residualPlane L p
  let Z := quadricIdeal L Q
  let m := e.hom ≫ I.subschemeι
  have cone : (coneIdeal k).comap m = (PanelB.pluckerIdeal k).comap D.subschemeι := calc
    _ = (coneIdeal k).comap (D.subschemeι ≫ graph (L p)) :=
      congrArg (fun g => (coneIdeal k).comap g) triangle
    _ = ((coneIdeal k).comap (graph (L p))).comap D.subschemeι :=
      Scheme.IdealSheafData.comap_comp _ _ _
    _ = _ := congrArg (fun J : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData =>
      J.comap D.subschemeι) (comap_cone_on_graph (solvedForm (L p)))
  have quad : (Z.subschemeι ≫ I.subschemeι).ker.comap m = Z.comap e.hom :=
    (Scheme.IdealSheafData.comap_comp _ e.hom I.subschemeι).trans
      (congrArg (fun J : I.subscheme.IdealSheafData => J.comap e.hom) (imageIdeal_on_plane I Z))
  change (coneIdeal k ⊔ (Z.subschemeι ≫ I.subschemeι).ker).comap m = _
  exact (Scheme.IdealSheafData.comap_sup _ _ m).trans (congrArg₂ (· ⊔ ·) cone quad)

/-- The supplied threefold projects isomorphically onto its closed image in
the two-row plane. The quadratic there is the given section via the displayed
line-bundle isomorphism, and the ambient hyperplane bundle pulls back to H. -/
theorem exists_ordinary_section {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L) (ind : LinearIndependent k L)
    (outside : Vertex.point k ∉ (linearIdeal L).support)
    (overField : j ≫ projToSpecCoeff k 10 = s) (image : j.ker = sectionIdeal L Q) :
    ∃ p : Fin 3, LinearIndependent k (residualRows L p) ∧
      ∃ (e : (residualPlane L p).subscheme ≅ (linearIdeal L).subscheme)
        (a : (Scheme.Modules.pullback e.hom).obj (RelativeQuadric.line (linearIdeal L).subschemeι) ≅
          cutTwist (residualPlane L p).subschemeι 2)
        (t : Γ(cutTwist (residualPlane L p).subschemeι 2, ⊤)) (h : X ⟶ (residualPlane L p).subscheme),
        e.hom ≫ (linearIdeal L).subschemeι = (residualPlane L p).subschemeι ≫ graph (L p) ∧
        t = a.hom.app ⊤ (pullbackGlobalSections e.hom (RelativeQuadric.line (linearIdeal L).subschemeι) Q) ∧
        (quadricIdeal L Q).comap e.hom = residualQuadricZero (residualPlane L p) t ∧
        IsClosedImmersion h ∧ h ≫ ((residualPlane L p).subschemeι ≫ graph (L p)) = j ∧
        h ≫ ((residualPlane L p).subschemeι ≫ projToSpecCoeff k 9) = s ∧
        h.ker = (PanelB.pluckerIdeal k).comap (residualPlane L p).subschemeι ⊔
          residualQuadricZero (residualPlane L p) t ∧
        Nonempty (cutTwist j 1 ≅ cutTwist (h ≫ (residualPlane L p).subschemeι) 1) := by
  obtain ⟨p, _, hi, e, triangle, _, base⟩ := exists_ordinary_plane_over L ind outside
  let D := residualPlane L p
  let I := linearIdeal L
  let Z := quadricIdeal L Q
  let M := RelativeQuadric.line I.subschemeι
  let m := e.hom ≫ I.subschemeι
  let a : (Scheme.Modules.pullback e.hom).obj M ≅ cutTwist D.subschemeι 2 :=
    (Scheme.Modules.pullbackComp e.hom I.subschemeι).app (twistingSheaf (polyGrading k 10) (2 : ℤ)) ≪≫
      projectedTwist (L p) D.subschemeι m triangle.symm 2
  let t := a.hom.app ⊤ (pullbackGlobalSections e.hom M Q)
  have cut : Z.comap e.hom = residualQuadricZero D t := transportZero L Q D e a
  letI : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion (e.hom ≫ I.subschemeι))
  have contains : m.ker ≤ j.ker := calc
    _ = I.subschemeι.ker := Scheme.Hom.ker_comp_of_isIso e.hom I.subschemeι
    _ ≤ (Z.subschemeι ≫ I.subschemeι).ker := Scheme.Hom.le_ker_comp _ _
    _ ≤ sectionIdeal L Q := by
      change (Z.subschemeι ≫ I.subschemeι).ker ≤ coneIdeal k ⊔ (Z.subschemeι ≫ I.subschemeι).ker
      exact le_sup_right
    _ = j.ker := image.symm
  let h := IsClosedImmersion.lift m j contains
  have pin : h ≫ m = j := IsClosedImmersion.lift_fac m j contains
  letI : IsClosedImmersion (h ≫ m) := by rw [pin]; infer_instance
  have through : h ≫ (D.subschemeι ≫ graph (L p)) = j :=
    (congrArg (fun g => h ≫ g) triangle.symm).trans pin
  refine ⟨p, hi, e, a, t, h, triangle, rfl, cut, IsClosedImmersion.of_comp_isClosedImmersion h m,
    through, ?_, ?_, ?_⟩
  · calc
      _ = h ≫ (e.hom ≫ (I.subschemeι ≫ projToSpecCoeff k 10)) := congrArg (fun g => h ≫ g) base.symm
      _ = (h ≫ m) ≫ projToSpecCoeff k 10 := by simp only [m, Category.assoc]
      _ = s := (congrArg (fun g => g ≫ projToSpecCoeff k 10) pin).trans overField
  · calc
      _ = j.ker.comap m := (AlgebraicGeometry.ker_comap_of_factorization j m h pin).symm
      _ = (sectionIdeal L Q).comap m := congrArg
        (fun J : (AlgebraicGeometry.Proj (polyGrading k 10)).IdealSheafData => J.comap m) image
      _ = _ := (sectionIdeal_on_ordinary_plane L Q p e triangle).trans
        (congrArg (fun J => (PanelB.pluckerIdeal k).comap D.subschemeι ⊔ J) cut)
  · exact ⟨projectedTwist (L p) (h ≫ D.subschemeι) j
      ((Category.assoc h D.subschemeι (graph (L p))).trans through) 1⟩

end FanoThreefolds.PanelE.GenusSix.Ordinary
