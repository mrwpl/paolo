import FanoThreefolds.NativeGenusSixConstructionOrdinarySection
import FanoThreefolds.NativeGenusSixConstructionQuotientCoordinates
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistGlobalSectionsPolynomial

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

private theorem eq_ideals_of_iso_comap {X Y : Scheme.{u}} (e : X ≅ Y)
    {I J : Y.IdealSheafData} (eq : I.comap e.hom = J.comap e.hom) : I = J := by
  have undo (D : Y.IdealSheafData) : (D.comap e.hom).comap e.inv = D :=
    (Scheme.IdealSheafData.comap_comp D e.inv e.hom).symm.trans
      ((congrArg (fun h => D.comap h) e.inv_hom_id).trans D.comap_id)
  exact (undo I).symm.trans ((congrArg (fun D : X.IdealSheafData => D.comap e.inv) eq).trans (undo J))

/-- Every relative quadratic section of the two-row plane is cut out by an actual
ambient homogeneous quadric over the original field, including a zero section. -/
theorem ambient_quadric_for_plane_section (K : Fin 2 → One k 9) (ind : LinearIndependent k K)
    (D : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData)
    (plane : D = ⨆ i, PanelG.RegularCut.equationIdeal (K i)) (t : Γ(cutTwist D.subschemeι 2, ⊤)) :
    ∃ F : polyGrading k 9 2, residualQuadricZero D t = (PanelG.RegularCut.equationIdeal F).comap D.subschemeι := by
  obtain ⟨b,hb,_,kernel⟩ := Coordinates.exists_row_substitution (n := 7) K ind (by decide)
  let m := embedding b hb
  letI : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion (embedding b hb))
  have image : m.ker = D := (embedding_kernel b hb K kernel).trans plane.symm
  let f := IsClosedImmersion.lift D.subschemeι m (D.ker_subschemeι.trans image.symm).le
  letI : IsIso f := IsClosedImmersion.isIso_lift D.subschemeι m (D.ker_subschemeι.trans image.symm)
  let e := asIso f
  have triangle : e.hom ≫ D.subschemeι = m := IsClosedImmersion.lift_fac _ _ _
  let M := cutTwist D.subschemeι 2
  let P := AlgebraicGeometry.Proj (polyGrading k 7)
  let T : P.Modules := twistingSheaf (polyGrading k 7) (2 : ℤ)
  let O := twistingSheaf (polyGrading k 9) (2 : ℤ)
  let E : (Scheme.Modules.pullback e.hom).obj M ≅ T :=
    (Scheme.Modules.pullbackComp e.hom D.subschemeι).app O ≪≫
      (Scheme.Modules.pullbackCongr triangle).app O ≪≫ twistIso b hb 2
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property M :=
    @FanoThreefolds.recognitionDivisorInvertible _ _ (PanelG.RegularCut.cutTwistInvertible D.subschemeι 2)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T :=
    @FanoThreefolds.recognitionDivisorInvertible _ _ (PanelG.RegularCut.cutBaseInvertible k 7 2)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property
      ((Scheme.Modules.pullback e.hom).obj M) := Stacks.Divisors.pullback_isInvertible e.hom M
  let t' := pullbackGlobalSections e.hom M t
  obtain ⟨F,hF⟩ := Stacks.ProjectiveSpace.Cohomology.surjective_degreeSection k 7 2
    (Scheme.Modules.Hom.app E.hom ⊤ t')
  have pull : (residualQuadricZero D t).comap e.hom = PanelG.RegularCut.equationIdeal F :=
    (Stacks.Divisors.zeroScheme_pullback e.hom M t).symm.trans
      ((Stacks.Divisors.zeroScheme_congr_iso E t').symm.trans
        (congrArg (fun w : Γ(T,⊤) => AlgebraicGeometry.zeroScheme P T w) hF.symm))
  obtain ⟨c,splits⟩ := exists_splitting b (linearPart_surjective b hb)
  let A := restrictForm c F
  have restricts : restrictForm b A = F := Subtype.ext (RingHom.congr_fun splits F.val)
  refine ⟨A, eq_ideals_of_iso_comap e (pull.trans ?_)⟩
  let I := PanelG.RegularCut.equationIdeal A
  calc
    PanelG.RegularCut.equationIdeal F = PanelG.RegularCut.equationIdeal (restrictForm b A) :=
      congrArg (fun z : polyGrading k 7 2 => PanelG.RegularCut.equationIdeal z) restricts.symm
    _ = I.comap m := (equation_comap b hb A).symm
    _ = I.comap (e.hom ≫ D.subschemeι) := congrArg (fun v => I.comap v) triangle.symm
    _ = _ := Scheme.IdealSheafData.comap_comp _ _ _

/-- The original ordinary section has a polarized presentation in P⁹ by the
Grassmannian ideal, two independent linear equations and one actual quadric. -/
theorem exists_ordinary_polynomial_presentation {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L) (ind : LinearIndependent k L)
    (outside : Vertex.point k ∉ (linearIdeal L).support)
    (overField : j ≫ projToSpecCoeff k 10 = s) (image : j.ker = sectionIdeal L Q) :
    ∃ (v : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (K : Fin 2 → One k 9)
      (F : polyGrading k 9 2), IsClosedImmersion v ∧ LinearIndependent k K ∧
      v ≫ projToSpecCoeff k 9 = s ∧
      v.ker = (PanelB.pluckerIdeal k ⊔ (⨆ i, PanelG.RegularCut.equationIdeal (K i))) ⊔
        PanelG.RegularCut.equationIdeal F ∧ Nonempty (cutTwist j 1 ≅ cutTwist v 1) := by
  obtain ⟨p,hi,_,_,t,h,_,_,_,closed,_,base,kerH,polarization⟩ :=
    exists_ordinary_section s j L Q ind outside overField image
  let D := residualPlane L p
  let v := h ≫ D.subschemeι
  letI : IsClosedImmersion h := closed
  obtain ⟨F,hF⟩ := ambient_quadric_for_plane_section (residualRows L p) hi D rfl t
  let A := PanelB.pluckerIdeal k
  let J := PanelG.RegularCut.equationIdeal F
  have kernel : h.ker = (A ⊔ J).comap D.subschemeι :=
    kerH.trans ((congrArg (fun I : D.subscheme.IdealSheafData => A.comap D.subschemeι ⊔ I) hF).trans
      (Scheme.IdealSheafData.comap_sup A J D.subschemeι).symm)
  refine ⟨v, residualRows L p, F, inferInstanceAs (IsClosedImmersion (h ≫ D.subschemeι)), hi,
    (Category.assoc h D.subschemeι _).trans base, ?_, polarization⟩
  calc
    v.ker = ((A ⊔ J).comap D.subschemeι).map D.subschemeι :=
      (Scheme.Hom.ker_comp h D.subschemeι).trans (congrArg (fun I => Scheme.IdealSheafData.map I D.subschemeι) kernel)
    _ = (A ⊔ J) ⊔ D := (Stacks.IdealSheaf.map_comap_of_isClosedImmersion D.subschemeι (A ⊔ J)).trans
      (congrArg (fun I => (A ⊔ J) ⊔ I) D.ker_subschemeι)
    _ = (A ⊔ D) ⊔ J := sup_right_comm _ _ _

end FanoThreefolds.PanelE.GenusSix.Ordinary

