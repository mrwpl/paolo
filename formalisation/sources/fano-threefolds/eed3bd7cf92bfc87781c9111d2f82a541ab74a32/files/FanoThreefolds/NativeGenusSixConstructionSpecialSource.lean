import FanoThreefolds.NativeGenusSixConstructionLeadingCoefficient
import FanoThreefolds.NativeGenusSixConstructionSpecialDirectionChart

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private theorem identify_chart_source {X V P : Scheme.{u}}
    (j : X ⟶ P) (m : V ⟶ P) [IsClosedImmersion j] [IsClosedImmersion m]
    (inside : m.ker ≤ j.ker) (D : V.IdealSheafData) (kernel : j.ker.comap m = D) :
    ∃ a : X ≅ D.subscheme, a.hom ≫ D.subschemeι ≫ m = j := by
  let h := IsClosedImmersion.lift m j inside
  have factor : h ≫ m = j := IsClosedImmersion.lift_fac m j inside
  letI : IsClosedImmersion (h ≫ m) := by rw [factor]; infer_instance
  letI : IsClosedImmersion h := IsClosedImmersion.of_comp_isClosedImmersion h m
  have eq : D.subschemeι.ker = h.ker :=
    D.ker_subschemeι.trans (kernel.symm.trans (AlgebraicGeometry.ker_comap_of_factorization j m h factor))
  let f := IsClosedImmersion.lift D.subschemeι h eq.le
  letI : IsIso f := IsClosedImmersion.isIso_lift D.subschemeι h eq
  let e : X ≅ D.subscheme := asIso f
  have first : e.hom ≫ D.subschemeι = h := IsClosedImmersion.lift_fac D.subschemeι h eq.le
  exact ⟨e, (Category.assoc e.hom D.subschemeι m).symm.trans
    ((congrArg (fun z => z ≫ m) first).trans factor)⟩

variable {k : Type u} [Field k] [CharZero k]

/-- On a plane containing the cone vertex, the supplied scheme is the actual
quadratic sheet in P⁷, over its original field, with every hyperplane twist. -/
theorem specialSource_of_coordinates {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L)
    (overField : j ≫ projToSpecCoeff k 10 = s) (image : j.ker = sectionIdeal L Q)
    (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
    (e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ (linearIdeal L).subscheme)
    (triangle : e.hom ≫ (linearIdeal L).subschemeι =
      embedding (Coordinates.extendRows b) (Coordinates.extendRows_span b hb))
    (F : polyGrading k 7 2) (cut : (quadricIdeal L Q).comap e.hom = PanelG.RegularCut.equationIdeal F) :
    let D := closedQuadrics (fullForms (pluckerForms b) F)
    ∃ a : X ≅ D.subscheme,
      a.hom ≫ D.subschemeι ≫ embedding (Coordinates.extendRows b) (Coordinates.extendRows_span b hb) = j ∧
      a.hom ≫ D.subschemeι ≫ projToSpecCoeff k 7 = s ∧
      ∀ n : ℤ, Nonempty ((Scheme.Modules.pullback a.hom).obj (cutTwist D.subschemeι n) ≅ cutTwist j n) := by
  let I := linearIdeal L
  let m := embedding (Coordinates.extendRows b) (Coordinates.extendRows_span b hb)
  let D := closedQuadrics (fullForms (pluckerForms b) F)
  letI : IsClosedImmersion m := inferInstanceAs
    (IsClosedImmersion (embedding (Coordinates.extendRows b) (Coordinates.extendRows_span b hb)))
  have plane : m = e.hom ≫ I.subschemeι := triangle.symm
  have inside : m.ker ≤ j.ker := by
    rw [plane, Scheme.Hom.ker_comp_of_isIso e.hom I.subschemeι, image]
    change I.subschemeι.ker ≤ coneIdeal k ⊔ ((quadricIdeal L Q).subschemeι ≫ I.subschemeι).ker
    exact (Scheme.Hom.le_ker_comp (quadricIdeal L Q).subschemeι I.subschemeι).trans le_sup_right
  have pull : j.ker.comap m = D := by
    rw [image, plane]
    exact suppliedSectionIdeal L Q b hb e triangle F cut
  obtain ⟨a, factor⟩ := identify_chart_source j m inside D pull
  refine ⟨a,factor,?_,fun n => ?_⟩
  · calc
      _ = a.hom ≫ D.subschemeι ≫ m ≫ projToSpecCoeff k 10 := by
        rw [embedding_over (Coordinates.extendRows b) (Coordinates.extendRows_span b hb)]
      _ = s := by simpa only [Category.assoc] using
        (congrArg (fun z => z ≫ projToSpecCoeff k 10) factor).trans overField
  · let T := twistingSheaf (polyGrading k 10) n
    let O := twistingSheaf (polyGrading k 7) n
    let w : (Scheme.Modules.pullback m).obj T ≅ O :=
      twistIso (Coordinates.extendRows b) (Coordinates.extendRows_span b hb) n
    exact ⟨(Scheme.Modules.pullback a.hom).mapIso ((Scheme.Modules.pullback D.subschemeι).mapIso w.symm) ≪≫
      (Scheme.Modules.pullback a.hom).mapIso ((Scheme.Modules.pullbackComp D.subschemeι m).app T) ≪≫
      (Scheme.Modules.pullbackComp a.hom (D.subschemeι ≫ m)).app T ≪≫
      (Scheme.Modules.pullbackCongr factor).app T⟩

end FanoThreefolds.PanelE.GenusSix.DirectionChart
