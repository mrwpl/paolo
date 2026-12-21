import FanoThreefolds.NativeGenusSixConstructionOrdinaryPolynomial
import FanoThreefolds.NativeGenusSixExistenceNineForms

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection hiding equationIdeal
open FanoThreefolds.PanelE.GenusSix
open FanoThreefolds.PanelG.RegularCut (equationIdeal)

universe u
namespace FanoThreefolds.PanelF.SpecialFamilyComparison.GM
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

private theorem reflect_ideals {X Y : Scheme.{u}} (e : X ≅ Y)
    {I J : Y.IdealSheafData} (h : I.comap e.hom = J.comap e.hom) : I = J := by
  have back (D : Y.IdealSheafData) : (D.comap e.hom).comap e.inv = D :=
    (Scheme.IdealSheafData.comap_comp D e.inv e.hom).symm.trans
      ((congrArg (fun f => D.comap f) e.inv_hom_id).trans D.comap_id)
  exact (back I).symm.trans ((congrArg (fun D : X.IdealSheafData => D.comap e.inv) h).trans (back J))

/-- Identify the three-row plane with projective seven-space. The polynomial
representing the pulled-back section lifts along the split linear substitution. -/
theorem lift_plane_quadric (L : Fin 3 → One k 10) (ind : LinearIndependent k L)
    (Q : QuadraticSection L) :
    ∃ A : polyGrading k 10 2,
      PanelE.GenusSix.quadricIdeal L Q = (equationIdeal A).comap (linearIdeal L).subschemeι := by
  obtain ⟨b,hb,_,kernel⟩ := Coordinates.exists_row_substitution (n := 7) L ind (by decide)
  let D := linearIdeal L
  let m := embedding b hb
  let closed : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion (embedding b hb))
  have image : m.ker = D := embedding_kernel b hb L kernel
  let f := IsClosedImmersion.lift D.subschemeι m (D.ker_subschemeι.trans image.symm).le
  let iso : IsIso f := IsClosedImmersion.isIso_lift D.subschemeι m (D.ker_subschemeι.trans image.symm)
  let e := asIso f
  have triangle : e.hom ≫ D.subschemeι = m := IsClosedImmersion.lift_fac _ _ _
  let M := RelativeQuadric.line D.subschemeι
  let P := AlgebraicGeometry.Proj (polyGrading k 7)
  let T : P.Modules := twistingSheaf (polyGrading k 7) (2 : ℤ)
  let O := twistingSheaf (polyGrading k 10) (2 : ℤ)
  let E : (Scheme.Modules.pullback e.hom).obj M ≅ T :=
    (Scheme.Modules.pullbackComp e.hom D.subschemeι).app O ≪≫
      (Scheme.Modules.pullbackCongr triangle).app O ≪≫ twistIso b hb 2
  let invM : AlgebraicGeometry.SheafOfModules.IsInvertible D.subscheme.sheaf.obj
      D.subscheme.ringCatSheaf.property M := RelativeQuadric.lineInvertible D.subschemeι
  let invT : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T :=
    @FanoThreefolds.recognitionDivisorInvertible _ _ (PanelG.RegularCut.cutBaseInvertible k 7 2)
  let invPull : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property
      ((Scheme.Modules.pullback e.hom).obj M) := Stacks.Divisors.pullback_isInvertible e.hom M
  let t := pullbackGlobalSections e.hom M Q
  obtain ⟨F,hF⟩ := Stacks.ProjectiveSpace.Cohomology.surjective_degreeSection k 7 2
    (Scheme.Modules.Hom.app E.hom ⊤ t)
  have pull : (PanelE.GenusSix.quadricIdeal L Q).comap e.hom = equationIdeal F :=
    (Stacks.Divisors.zeroScheme_pullback e.hom M Q).symm.trans
      ((Stacks.Divisors.zeroScheme_congr_iso E t).symm.trans
        (congrArg (fun w : Γ(T,⊤) => AlgebraicGeometry.zeroScheme P T w) hF.symm))
  obtain ⟨c,splits⟩ := exists_splitting b (linearPart_surjective b hb)
  let A := restrictForm c F
  have restricts : restrictForm b A = F := Subtype.ext (RingHom.congr_fun splits F.val)
  let I := equationIdeal A
  have ambient : equationIdeal F = (I.comap D.subschemeι).comap e.hom := by
    calc
      equationIdeal F = equationIdeal (restrictForm b A) :=
        congrArg (fun z : polyGrading k 7 2 => equationIdeal z) restricts.symm
      _ = I.comap m := (equation_comap b hb A).symm
      _ = I.comap (e.hom ≫ D.subschemeι) := congrArg (fun v => I.comap v) triangle.symm
      _ = _ := Scheme.IdealSheafData.comap_comp _ _ _
  exact ⟨A,reflect_ideals e (pull.trans ambient)⟩

/-- The intersection ideal is preserved on the supplied projective space. -/
theorem lift_section (L : Fin 3 → One k 10) (ind : LinearIndependent k L) (Q : QuadraticSection L) :
    ∃ F : polyGrading k 10 2, sectionIdeal L Q = sectionIdeal L (restrictQuadric L F) := by
  obtain ⟨F,h⟩ := lift_plane_quadric L ind Q
  have same : PanelE.GenusSix.quadricIdeal L Q =
      PanelE.GenusSix.quadricIdeal L (restrictQuadric L F) :=
    h.trans (Existence.restrictedQuadric_ideal L F).symm
  refine ⟨F,?_⟩
  dsimp only [sectionIdeal]
  rw [same]

end FanoThreefolds.PanelF.SpecialFamilyComparison.GM
