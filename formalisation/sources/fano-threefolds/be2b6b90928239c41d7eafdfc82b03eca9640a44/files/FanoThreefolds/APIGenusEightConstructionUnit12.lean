import FanoThreefolds.APIGenusEightConstructionUnit11
import FanoThreefolds.PanelBGrassmannianPicardAdjunction

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.SheafOfModules
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection degreeSection_zero)
open FanoThreefolds.PanelB.LinearSection
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

instance ambientTwistInv (k : Type u) [Field k] (a : ℤ) : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 14)) (twistingSheaf (polyGrading k 14) a) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _ (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 14) a
instance twistInv {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) (a : ℤ) : Stacks.Ample.IsInvertibleModule X (sectionTwist j a) := isInvertible_pullbackObj j (twistingSheaf _ a)

theorem twistAmple {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) [IsClosedImmersion j] : Scheme.Modules.IsAmple X (sectionTwist j 1) := isAmple_pullback_of_isFinite j _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2 (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 14))

noncomputable def twistHom {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) : ℤ →+ X.picardGroup :=
  (pullbackPicardHom j).comp (Stacks.PicardUFD.twistPicardHom k 14)
theorem twistHom_apply {k : Type u} [Field k] {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 14)) (a : ℤ) : twistHom j a = X.picardClass (sectionTwist j a) ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (twistInv j a)) :=
  pullbackPicardHom_picardClass j _ (Stacks.PicardUFD.isInvertible_twistingSheaf k 14 a)

namespace Frame
noncomputable def lineForms (k : Type u) [Field k] : Fin 15 → One k 1 := ![variableForm k 1 0,variableForm k 1 1,0,0,0,0,0,0,0,0,0,0,0,0,0]

theorem lineForms_span (k : Type u) [Field k] : Submodule.span k (Set.range (lineForms k)) = ⊤ := by
  apply top_unique; rw [← (variableBasis k 1).span_eq]; apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩; rw [variableBasis_apply]; fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

noncomputable abbrev lineAmbient (k : Type u) [Field k] := embedding (lineForms k) (lineForms_span k)

theorem lineForms_kill (k : Type u) [Field k] (i : Fin 15) : restrictForm (lineForms k) (pluckerQuadrics k i) = 0 := by
  apply Subtype.ext; change substitution (lineForms k) (pluckerQuadrics k i).val = 0
  fin_cases i <;> simp [pluckerQuadrics,threeTermQuadric,substitution_X,lineForms]

theorem line_factors (k : Type u) [Field k] : grassmannIdeal k ≤ (lineAmbient k).ker := by
  let f := lineAmbient k
  apply iSup_le; intro i
  rw [← Scheme.IdealSheafData.map_bot,Scheme.IdealSheafData.le_map_iff_comap_le]
  change (equationIdeal 14 2 (pluckerQuadrics k i)).comap f ≤ ⊥
  rw [equation_comap,lineForms_kill]
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let T : P.Modules := twistingSheaf (polyGrading k 1) (2 : ℤ)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property T := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _ (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 1) 2
  simp only [equationIdeal,degreeSection_zero]; exact (AlgebraicGeometry.zeroScheme_zero (X := P) T).le

noncomputable def schubertLine (k : Type u) [Field k] : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ (grassmannIdeal k).subscheme := IsClosedImmersion.lift (grassmannIdeal k).subschemeι (lineAmbient k) (by rw [Scheme.IdealSheafData.ker_subschemeι]; exact line_factors k)

@[reassoc] theorem line_fac (k : Type u) [Field k] : schubertLine k ≫ (grassmannIdeal k).subschemeι = lineAmbient k := IsClosedImmersion.lift_fac _ _ _
noncomputable def line_twist (k : Type u) [Field k] (a : ℤ) : (Scheme.Modules.pullback (schubertLine k)).obj (sectionTwist (grassmannIdeal k).subschemeι a) ≅ twistingSheaf (polyGrading k 1) a :=
  (Scheme.Modules.pullbackComp (schubertLine k) (grassmannIdeal k).subschemeι).app _ ≪≫ (Scheme.Modules.pullbackCongr (line_fac k)).app _ ≪≫ twistIso (lineForms k) (lineForms_span k) a

theorem twistHom_line {k : Type u} [Field k] (a : ℤ) : pullbackPicardHom (schubertLine k) (twistHom (grassmannIdeal k).subschemeι a) = Stacks.PicardUFD.twistPicardHom k 1 a := by
  let j := (grassmannIdeal k).subschemeι
  refine (congrArg (pullbackPicardHom (schubertLine k)) (twistHom_apply j a)).trans ?_
  refine (pullbackPicardHom_picardClass (schubertLine k) (sectionTwist j a) ((isInvertible_iff_algebraicGeometry _ _ _).2 (twistInv j a))).trans ?_
  refine Eq.trans ?_ (Stacks.PicardUFD.twistPicardHom_apply k 1 a).symm
  exact ((AlgebraicGeometry.Proj (polyGrading k 1)).picardClass_eq_iff _ _ _ _).2 ⟨line_twist k a⟩

theorem ambient_picard_generator (k : Type u) [Field k] [CharZero k] : Function.Bijective (twistHom (grassmannIdeal k).subschemeι) := by
  let t := Stacks.PicardUFD.twistPicardAddEquiv k 1 (by decide)
  let deg := t.symm.toAddMonoidHom.comp (pullbackPicardHom (schubertLine k))
  let f := twistHom (grassmannIdeal k).subschemeι
  have one : deg (f 1) = 1 := by
    change t.symm (pullbackPicardHom (schubertLine k) (twistHom (grassmannIdeal k).subschemeι 1)) = 1
    rw [twistHom_line]; exact t.symm_apply_apply _
  obtain ⟨g,hg⟩ := ambient_picard_cyclic k
  have gen := (FanoThreefolds.PanelB.cyclic_polarization_detected_by_one g (f 1) hg deg one).1
  have maps : f = zmultiplesHom _ (f 1) := by
    apply AddMonoidHom.ext; intro n; change f n = n • f 1; rw [← map_zsmul]; simp
  change Function.Bijective f
  rw [maps]; exact gen

end Frame
end FanoThreefolds.PanelE.API20261208.GenusEight