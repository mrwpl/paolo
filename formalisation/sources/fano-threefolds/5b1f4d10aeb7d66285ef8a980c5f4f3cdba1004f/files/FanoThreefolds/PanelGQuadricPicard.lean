import FanoThreefolds.PanelGQuadricGeometry
import FanoThreefolds.CubicPicardAlgebraization
import FanoThreefolds.CubicPicard
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClass_comp
  picardRepresentative classOf_picardRepresentative pullbackClass_classOf)
open Stacks.PuncturedSpectrumPicard (classModule)
open Stacks.Algebraization

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelG

/-- A nonzero quadric in projective four-space is an ample effective Cartier divisor.
The sheaf attached to its ideal is identified with the actual second Serre twist. -/
theorem isAmple_quadric_divisorSheaf (k : Type u) [Field k] (F : polyGrading k 4 2)
    (hF : (F : MvPolynomial (Fin 5) k) ≠ 0) :
    letI := quadricEquation_cartier k F hF
    Scheme.Modules.IsAmple (AlgebraicGeometry.Proj (polyGrading k 4))
      (Stacks.Divisors.divisorSheaf (quadricThreefoldIdeal k F)) := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (twistingSheaf G a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover a
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI hJ := quadricEquation_cartier k F hF
  let L : P.Modules := twistingSheaf G 2
  let g := degreeSection G 2 F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val g
  have ht : t.eval (op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) L t
    (ht.symm ▸ Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 2 F hF)
  have eqD : zeroScheme P L (t.eval (op ⊤)) = quadricThreefoldIdeal k F :=
    congrArg (zeroScheme P L) ht
  let e : L ≅ Stacks.Divisors.divisorSheaf (quadricThreefoldIdeal k F) :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf eqD)
  obtain ⟨pow⟩ :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
      G cover 2
  letI : Stacks.Ample.IsInvertibleModule P (Stacks.Ample.tensorPowModule P (twistingSheaf G 1) 2) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule P (twistingSheaf G 1) 2
  have hpow := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P)
    (twistingSheaf G 1) 2 (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4)
  exact Scheme.Modules.isAmple_of_iso (pow ≪≫ e)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 hpow)

/-- Every Picard class of the quadric extends to ambient projective four-space along
the supplied closed immersion. -/
theorem surjective_pullbackPicardHom_quadric {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 2) (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (hJ : j.ker = quadricThreefoldIdeal k F) : Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom j) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let p := projToSpecCoeff k 4
  let D := quadricThreefoldIdeal k F
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  letI : IsVariety k p := IsVariety.mk
  letI : IsProperVariety k p := IsProperVariety.mk
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace P := (quasiCompact_iff_compactSpace p).mp inferInstance
  letI : IsNoetherian P := ⟨⟩
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := quadricEquation_cartier k F hF
  obtain ⟨hS, h4, hfactorial⟩ := projectiveFour_serre_dimension_factorial k
  have hd : ((3 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim P := by rw [h4]; norm_num
  have hs : Function.Surjective (schemePullbackClass (D ^ (0 + 1)).subschemeι) := by
    intro c
    obtain ⟨M, hM, h₀⟩ := exists_picard_idealPowerStageModules k D inferInstance c
    exact exists_ambient_picardClass_of_idealPowerStageModules p D (isAmple_quadric_divisorSheaf k F hF)
      hS hd hfactorial c M hM h₀
  have hD : Function.Surjective (schemePullbackClass D.subschemeι) := by
    have hbase : D ^ (0 + 1 : ℕ) = D := pow_one D
    exact (congrArg (fun I : P.IdealSheafData =>
      Function.Surjective (schemePullbackClass I.subschemeι)) hbase).mp hs
  obtain ⟨e, he⟩ := quadricPresentation j F hJ
  intro c
  obtain ⟨a, ha⟩ := hD (schemePullbackClass e.inv c)
  refine ⟨a, ?_⟩
  rw [← schemePullbackClass_eq_pullbackPicardHom, ← he, ← schemePullbackClass_comp, ha,
    schemePullbackClass_comp, e.hom_inv_id, Stacks.Picard.schemePullbackClass_id]

end FanoThreefolds.PanelG
