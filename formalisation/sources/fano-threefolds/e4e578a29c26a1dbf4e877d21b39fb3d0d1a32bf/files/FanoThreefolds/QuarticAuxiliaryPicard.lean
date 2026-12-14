import FanoThreefolds.CubicPicardAlgebraization
import FanoThreefolds.CubicPicardAmbient
import FanoThreefolds.DoubleCoverAlgebraCore
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImage
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedForgetColimits
import StacksFrontier.AlgebraicGeometry.PicardGroup.TensorPower

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.Picard (schemePullbackClass schemePullbackClass_comp)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- The quartic in ordinary projective four-space used for descent to a double solid. -/
noncomputable def quarticAuxiliaryIdeal {k : Type u} [Field k] (G : polyGrading k 4 4) :
    (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (4 : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading k 4) 4) (degreeSection (polyGrading k 4) 4 G)

theorem quarticAuxiliary_cartier {k : Type u} [Field k] (G : polyGrading k 4 4) (hG : G.val ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (quarticAuxiliaryIdeal G) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (4 : ℤ)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := P) _ _
    (Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 4 G hG)

theorem quarticAuxiliary_divisorAmple {k : Type u} [Field k] (G : polyGrading k 4 4) (hG : G.val ≠ 0) :
    letI := quarticAuxiliary_cartier G hG
    Scheme.Modules.IsAmple (AlgebraicGeometry.Proj (polyGrading k 4))
      (Stacks.Divisors.divisorSheaf (quarticAuxiliaryIdeal G)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let A := polyGrading k 4
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  let T : ℤ → P.Modules := twistingSheaf A
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (T n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A cover n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI := quarticAuxiliary_cartier G hG
  let s := degreeSection A 4 G
  let t := Stacks.PresheafOfModules.sectionOfTop (T 4).val s
  have ev : t.eval (op ⊤) = s := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have ht := isRegularSection_of_eval_top_ne_zero (X := P) (T 4) t
    (ev.trans_ne (Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 4 G hG))
  have eD : zeroScheme P (T 4) (t.eval (op ⊤)) = quarticAuxiliaryIdeal G := congrArg (zeroScheme P (T 4)) ev
  obtain ⟨pow⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
    A cover 4
  let pw := Stacks.Ample.tensorPowModule P (T 1) (4 : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P pw := Stacks.Ample.isInvertibleModule_tensorPowModule P (T 1) 4
  have ample := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := P)
    (T 1) 4 (by decide) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4)
  exact Scheme.Modules.isAmple_of_iso
    (pow ≪≫ invertibleSheafIsoZeroSchemeOfIsRegularSection (T 4) t ht ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf eD))
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P pw).2 ample)

/-- Algebraization on projective four-space extends each line bundle on an ample Cartier divisor.
No smoothness hypothesis on the divisor is required. -/
theorem projectiveFour_ampleCartier_picardSurjective {k : Type u} [Field k]
    (D : (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (hD : Scheme.Modules.IsAmple _ (Stacks.Divisors.divisorSheaf D)) :
    Function.Surjective (schemePullbackClass D.subschemeι) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let p := projToSpecCoeff k 4
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  letI : IsVariety k p := IsVariety.mk
  letI : IsProperVariety k p := IsProperVariety.mk
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace P := (quasiCompact_iff_compactSpace p).mp inferInstance
  letI : IsNoetherian P := ⟨⟩
  obtain ⟨serre, dim, factorial⟩ := projectiveFour_serre_dimension_factorial k
  have low : ((3 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim P := by rw [dim]; norm_num
  have liftClasses : Function.Surjective (schemePullbackClass (D ^ (0 + 1 : ℕ)).subschemeι) := by
    intro c
    obtain ⟨M, hM, iso⟩ := exists_picard_idealPowerStageModules k D inferInstance c
    exact exists_ambient_picardClass_of_idealPowerStageModules p D hD serre low factorial c M hM iso
  exact (congrArg (fun I : P.IdealSheafData =>
    Function.Surjective (schemePullbackClass I.subschemeι)) (pow_one D)).mp liftClasses

/-- Hyperplane generation for the ordinary auxiliary quartic, on its actual zero scheme. -/
theorem quarticAuxiliary_picardSurjective {k : Type u} [Field k] (G : polyGrading k 4 4)
    (hG : G.val ≠ 0) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom (quarticAuxiliaryIdeal G).subschemeι) := by
  letI := quarticAuxiliary_cartier G hG
  intro c
  obtain ⟨a, ha⟩ := projectiveFour_ampleCartier_picardSurjective (quarticAuxiliaryIdeal G)
    (quarticAuxiliary_divisorAmple G hG) c
  exact ⟨a, (schemePullbackClass_eq_pullbackPicardHom _ a).symm.trans ha⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.SheafOfModules (schemeTensorPower isInvertible_schemeTensorPower pullbackPicardHom)
open Stacks.SheafOfModules.Invertible (tensorProductLeftUnitor)
universe u

namespace FanoThreefolds

private noncomputable local instance auxiliaryBiproducts (X : Scheme.{u}) : HasBinaryBiproducts X.Modules :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- If the odd summand embeds into the unit, twisting the split algebra embeds it into two
copies of the twist. A line which trivializes upstairs must have a nonzero section downstairs. -/
private theorem quarticAuxiliary_nontrivial_sections {X Y : Scheme.{u}} [IsIntegral X] (q : Y ⟶ X)
    (N : X.Modules) (j : N ⟶ doubleCoverStructure X) [Mono j]
    (split : (Scheme.Modules.pushforward q).obj (doubleCoverStructure Y) ≅
      (doubleCoverStructure X) ⊞ N)
    (L : X.Modules) (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L)
    (triv : (Scheme.Modules.pullback q).obj L ≅ doubleCoverStructure Y) :
    Nontrivial Γ(L, ⊤) := by
  let O : X.Modules := doubleCoverStructure X
  let A : Y.Modules := doubleCoverStructure Y
  let p := Scheme.Modules.pushforward q
  let T := Stacks.ProjectionFormula.tensorRightInvertible X L
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := hL
  letI : T.IsEquivalence := Stacks.ProjectionFormula.isEquivalence_tensorRightInvertible X L
  letI : T.Additive := Stacks.ProjectionFormula.additive_tensorRightInvertible X L
  letI : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBiproducts T
  let e : T.obj (p.obj A) ≅ p.obj ((Scheme.Modules.pullback q).obj L) :=
    ((Stacks.ProjectionFormula.pushforwardTensorRightNatIso q L).app A).symm ≪≫
      p.mapIso (tensorProductLeftUnitor Y.presheaf Y.ringCatSheaf.property _)
  let u : T.obj O ≅ L := tensorProductLeftUnitor X.presheaf X.ringCatSheaf.property _
  let v : O ⟶ L ⊞ L := biprod.inl ≫ split.inv ≫ (p.mapIso triv).inv ≫ e.inv ≫
    (T.mapIso split).hom ≫ T.map (biprod.map (𝟙 O) j) ≫ (T.mapBiprod O O).hom ≫
      (biprod.mapIso u u).hom
  letI : Mono v := by dsimp only [v]; infer_instance
  by_contra! hs
  have coordinate : Subsingleton (L.val.obj (op (⊤ : X.Opens))) := hs
  have hz (x : Γ(L ⊞ L, ⊤)) : x = 0 :=
    _root_.SheafOfModules.biprodSections_ext L L (op ⊤)
      (coordinate.elim _ _) (coordinate.elim _ _)
  have bad : (1 : Γ(X, ⊤)) = 0 := Stacks.AlgebraicGeometry.Modules.injective_app_of_mono v ⊤
    ((hz _).trans (hz _).symm)
  exact one_ne_zero bad

/-- Pullback detects integral Picard classes for a cover whose pushforward splits as a unit
and a subsheaf of that unit. This applies to the auxiliary square root of the branch coordinate. -/
theorem doubleSolid_picardPullback_injective_of_split {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [UniversallyClosed s] (q : Y ⟶ X)
    (N : X.Modules) (j : N ⟶ doubleCoverStructure X) [Mono j]
    (split : (Scheme.Modules.pushforward q).obj (doubleCoverStructure Y) ≅
      (doubleCoverStructure X) ⊞ N) :
    Function.Injective (pullbackPicardHom q) := by
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  change pullbackPicardHom q (X.picardClass (L : X.Modules) hL) = 0 at hc
  have sections (M : X.Modules) (hM : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M)
      (hm : pullbackPicardHom q (X.picardClass M hM) = 0) : Nontrivial Γ(M, ⊤) := by
    have eq := (Stacks.SheafOfModules.pullbackPicardHom_picardClass q M hM).symm.trans hm
    obtain ⟨e⟩ := (Y.picardClass_eq_zero_iff _ _).1 eq
    exact quarticAuxiliary_nontrivial_sections q N j split M hM e
  let I : X.Modules := schemeTensorPower X L hL (-1)
  have hI := isInvertible_schemeTensorPower X L hL (-1)
  have hi : pullbackPicardHom q (X.picardClass I hI) = 0 := calc
    _ = pullbackPicardHom q ((-1 : ℤ) • X.picardClass L hL) :=
      congrArg (pullbackPicardHom q) (Stacks.SheafOfModules.picardClass_schemeTensorPower X L hL (-1))
    _ = (-1 : ℤ) • pullbackPicardHom q (X.picardClass L hL) := map_zsmul _ _ _
    _ = 0 := (congrArg ((-1 : ℤ) • ·) hc).trans (smul_zero _)
  letI := sections L hL hc
  letI := sections I hI hi
  obtain ⟨a, ha⟩ := exists_ne (0 : Γ(L, ⊤))
  obtain ⟨b, hb⟩ := exists_ne (0 : Γ(I, ⊤))
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hL
  apply (X.picardClass_eq_zero_iff L hL).2
  exact isTrivial_of_eval_top_ne_zero_of_inverse k s L
    (Stacks.PresheafOfModules.sectionOfTop L.val a) ((Stacks.PresheafOfModules.sectionOfTop_val_top L.val a).trans_ne ha)
    (Stacks.PresheafOfModules.sectionOfTop I.val b) ((Stacks.PresheafOfModules.sectionOfTop_val_top I.val b).trans_ne hb)

end FanoThreefolds

end

