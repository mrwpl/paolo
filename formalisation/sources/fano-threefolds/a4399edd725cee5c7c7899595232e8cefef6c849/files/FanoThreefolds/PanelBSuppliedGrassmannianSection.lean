import FanoThreefolds.PanelBGrassmannianPicardAdjunction
import FanoThreefolds.CubicNumericalPicard
import FanoThreefolds.CubicIndex
import FanoThreefolds.PanelBCartierCutDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.IsomorphismInvariance
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
import FanoThreefolds.PanelBNativeLinearSection
import FanoThreefolds.PanelBGrassmannianProjectionFiber

section
section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (schemeTensor schemeTensorPower)
universe u
namespace FanoThreefolds.PanelB
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

@[instance_reducible] noncomputable local instance panelBSectionInvariantsMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- No intersection-number calculation is needed for primitivity: the degree of the ample
hyperplane on one actual proper curve detects its non-torsion. -/
theorem section_picard_numerical {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    (hd : topologicalKrullDim X = 3) (gen : Function.Surjective (sectionTwistHom j)) :
    let H := sectionTwist j 1
    ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
      Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
      MMP.Mori.picardNumber (j ≫ projToSpecCoeff k 9) = 1 := by
  let H := sectionTwist j 1
  let s := j ≫ projToSpecCoeff k 9
  let hk := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 (sectionTwistInvertible j 1)
  let h := X.picardClass H hk
  have surj : Function.Surjective (zmultiplesHom X.picardGroup h) := by
    intro z
    obtain ⟨n,hn⟩ := gen z
    refine ⟨n,?_⟩
    change n • h = z
    rw [← show sectionTwistHom j 1 = h from sectionTwistHom_apply j 1]
    exact (DFunLike.congr_fun ((zmultiplesHom X.picardGroup).apply_symm_apply (sectionTwistHom j)) n).trans hn
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  let B := picardIntersection k s C.ι 1 C.dim_le
  let f := B.toLinearMap (fun _ => h) 0
  have val : B (fun _ => h) = C.degree k H :=
    (picardIntersection_picardClass k s C.ι 1 C.dim_le (fun _ => H)).trans
      (intersectionNumber_one_eq_invertibleCurveDegree k s C.ι C.dim_le H)
  have pos : 0 < f h := by
    simpa [f,MultilinearMap.toLinearMap_apply,Function.update_eq_self,val] using
      (properCurve_degree_pos_of_ample s H C (sectionTwist_ample j))
  have inj : Function.Injective (zmultiplesHom X.picardGroup h) := by
    intro n m eq
    change n • h = m • h at eq
    have factors : n * f h = m * f h := by
      simpa [map_zsmul,zsmul_eq_mul] using congrArg f eq
    exact mul_right_cancel₀ pos.ne' factors
  exact ⟨hk,⟨inj,surj⟩,picardNumber_one_of_ample_picardGenerator s H C (sectionTwist_ample j) surj⟩

theorem section_anticanonical {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    (can : canonicalBundle (j ≫ projToSpecCoeff k 9) ≅ sectionTwist j (-2)) :
    let w := canonicalBundle (j ≫ projToSpecCoeff k 9)
    let H := sectionTwist j 1
    ∃ (_hw : Stacks.Ample.IsInvertibleModule X w) (_ha : Stacks.Ample.IsInvertibleModule X (sheafDual w)),
      Nonempty (sheafDual w ≅ H ⊗ H) ∧ Scheme.Modules.IsAmple X (sheafDual w) := by
  let T := sectionTwist j
  let H := T 1
  let w := canonicalBundle (j ≫ projToSpecCoeff k 9)
  let square := sectionTwistProduct j 1 1 2 (by decide)
  let prod : w ⊗ (H ⊗ H) ≅ 𝟙_ X.Modules := whiskerRightIso can (H ⊗ H) ≪≫ whiskerLeftIso (T (-2)) square ≪≫
    sectionTwistProduct j (-2) 2 0 (by decide) ≪≫ sectionTwistZero j
  let HH : X.Modules := H ⊗ H
  let anti : HH ≅ sheafDual w :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 w HH prod
  let eA := square.symm ≪≫ anti
  letI (a : ℤ) : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (T a) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (sectionTwistInvertible j a)
  letI hw := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 can.symm).toAlgebraicGeometry
  letI hA := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 eA).toAlgebraicGeometry
  exact ⟨hw,hA,⟨anti.symm⟩,Scheme.Modules.isAmple_of_iso eA
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X (T 2)).2 (sectionTwist_positiveAmple j 2 (by decide)))⟩

theorem section_maximal_root {X : Scheme.{u}} (H A : X.Modules)
    (iH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (iA : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H iH))) (sq : A ≅ H ⊗ H) :
    Nonempty (A ≅ schemeTensorPower X H iH 2) ∧ ∀ r : ℤ, 0 < r → ∀ (L : X.Modules)
      (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
      Nonempty (A ≅ schemeTensorPower X L i r) → r ≤ 2 := by
  let c := X.picardClass H iH
  have twice : X.picardClass A iA = (2:ℤ) • c :=
    ((X.picardClass_eq_iff A (schemeTensor X H H) iA
      (Stacks.SheafOfModules.isInvertible_schemeTensor X H H iH iH)).2 ⟨sq⟩).trans
      ((Stacks.SheafOfModules.picardClass_schemeTensor X H H iH iH).trans (two_zsmul c).symm)
  refine ⟨(tensorPowerIso_iff_picardClass_eq_zsmul A H iA iH 2).2 twice,?_⟩
  intro r _ L i root
  obtain ⟨a,ha⟩ := gen.2 (X.picardClass L i)
  change a • c = _ at ha
  have same := twice.symm.trans ((tensorPowerIso_iff_picardClass_eq_zsmul A L iA i r).1 root)
  rw [←ha,smul_smul] at same
  have coeff : (2:ℤ) = r*a := gen.1 same
  exact Int.le_of_dvd (by decide : (0:ℤ)<2) ⟨a,coeff⟩

/-- Assembly for the literal supplied source, with the remaining numeric Grassmannian degree
isolated as the cube of its actual restriction of O(1). -/
theorem degreeFiveConclusion_of_supplied_cube {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 9 1) (lin : LinearIndependent k L) (ker : j.ker = linearSectionIdeal k L)
    (sm : Smooth (j ≫ projToSpecCoeff k 9)) (hd : topologicalKrullDim X = 3)
    (cube : selfIntersectionNumber k (j ≫ projToSpecCoeff k 9) (𝟙 X) 3 hd.le (sectionTwist j 1) = 5) :
    DegreeFiveConclusion j := by
  let s := j ≫ projToSpecCoeff k 9
  let H := sectionTwist j 1
  let w := canonicalBundle s
  let A := sheafDual w
  obtain ⟨proj,integral,⟨can⟩,gen⟩ := suppliedSection_canonical_picard j L lin ker sm hd
  letI := integral
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 9))
  obtain ⟨hw,hA,⟨sq⟩,amp⟩ := section_anticanonical j can
  letI := hw
  letI := hA
  obtain ⟨iH,bij,rho⟩ := section_picard_numerical j hd gen
  have iA := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA
  obtain ⟨root,maximum⟩ := section_maximal_root H A iH iA bij sq
  have vol : selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 40 := by
    rw [cube_of_tensorSquare s hd.le H A sq,cube]
    decide
  exact ⟨proj,sm,integral,hd,inferInstance,sectionTwistInvertible j 1,hw,hA,⟨can⟩,⟨sq⟩,
    sectionTwist_ample j,amp,cube,vol,iH,bij,rho,root,maximum⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelB

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- The projective degree of the given ideal, measured intrinsically by its actual
restricted hyperplane sheaf and the numerical intersection number. -/
noncomputable abbrev embeddedHyperplanePower {k : Type u} [Field k]
    (I : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData)
    (d : ℕ) (dim : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞)) : ℤ :=
  selfIntersectionNumber k (I.subschemeι ≫ projToSpecCoeff k 9) (𝟙 I.subscheme)
    d dim (sectionTwist I.subschemeι 1)

private theorem embeddedHyperplanePower_congr {k : Type u} [Field k]
    {I J : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData} (eqn : I = J)
    (d : ℕ) (hi : topologicalKrullDim I.subscheme ≤ (d : WithBot ℕ∞))
    (hj : topologicalKrullDim J.subscheme ≤ (d : WithBot ℕ∞)) :
    embeddedHyperplanePower I d hi = embeddedHyperplanePower J d hj := by
  subst J
  rfl

/-- Cutting once with the next original linear equation preserves the projective degree.
The restriction comparison uses the actual closed-immersion image on the preceding prefix. -/
theorem prefix_hyperplane_power_step {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) (n : Fin 3) (d : ℕ)
    (hp : topologicalKrullDim (prefixIdeal c n.castSucc).subscheme ≤ (d + 1 : ℕ))
    (hy : topologicalKrullDim (prefixIdeal c n.succ).subscheme = (d : WithBot ℕ∞)) :
    embeddedHyperplanePower (prefixIdeal c n.succ) d hy.le =
      embeddedHyperplanePower (prefixIdeal c n.castSucc) (d+1) hp := by
  let I := prefixIdeal c n.castSucc
  let J := prefixIdeal c n.succ
  let D := prefixStepIdeal c n
  let e := prefixStepIso c n
  let g := prefixStepMap c n
  let s := I.subschemeι ≫ projToSpecCoeff k 9
  let t := J.subschemeι ≫ projToSpecCoeff k 9
  let H := sectionTwist I.subschemeι 1
  let H' := sectionTwist J.subschemeι 1
  let pb := (Scheme.Modules.pullback g).obj H
  letI := prefixIntegral c h n.castSucc
  letI := prefixIntegral c h n.succ
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := prefixStepIdeal_cartier c h n
  letI : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (e.hom ≫ D.subschemeι))
  letI : Stacks.Ample.IsInvertibleModule J.subscheme pb := isInvertible_pullbackObj g H
  have ambient : g ≫ I.subschemeι = J.subschemeι := prefixStepMap_toAmbient c n
  have triangle : g ≫ s = t := by simp only [s,t,← Category.assoc,ambient]
  let pol : pb ≅ H' := (Scheme.Modules.pullbackComp g I.subschemeι).app (twistingSheaf _ 1) ≪≫
    (Scheme.Modules.pullbackCongr ambient).app (twistingSheaf _ 1)
  have hd : topologicalKrullDim D.subscheme = (d : WithBot ℕ∞) :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm.trans hy
  have ek : e.hom.ker = ⊥ :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mp (inferInstance : IsIso e.hom)
  have hk : g.ker = D := by
    change (e.hom ≫ D.subschemeι).ker = D
    rw [Scheme.Hom.ker_comp,ek,Scheme.IdealSheafData.map_bot,Scheme.IdealSheafData.ker_subschemeι]
  have step := selfIntersection_cartier_cut s g d hp hy H D hk hd.le (prefixStep_divisorSheaf c h n)
  have swap := intersectionNumber_eq_of_forall_iso k t (𝟙 J.subscheme) d hy.le
    (fun _ => H') (fun _ => pb) (fun _ => ⟨pol.symm⟩)
  have base := intersectionNumber_congr_structure k triangle.symm (𝟙 J.subscheme) d hy.le
    (fun _ => pb)
  exact swap.trans (base.trans step)

theorem pluckerDimensionSix (k : Type u) [Field k] [IsAlgClosed k] :
    topologicalKrullDim (pluckerIdeal k).subscheme = 6 := by
  let c : Fin 3 × Fin 10 → k := 0
  have nz := coefficient_linearSection_nonempty (prefixNet c 0)
  rw [prefixNet_zero_ideal] at nz
  letI : Nonempty (pluckerIdeal k).subscheme := nz
  letI := grassmann_smoothOfRelativeDimension k
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 6 (grassmannStructure k)

/-- The three equations give consecutive Cartier cuts in dimensions six, five and four. -/
theorem prefixThree_cube_eq_grassmann_sixth {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (c : Fin 3 × Fin 10 → k) (h : IsSmoothExpectedSection k c) :
    embeddedHyperplanePower (prefixIdeal c 3) 3 (prefixNet_topologicalKrullDim c h 3).le =
      embeddedHyperplanePower (pluckerIdeal k) 6 (pluckerDimensionSix k).le := by
  let v (n : Fin 4) := embeddedHyperplanePower (prefixIdeal c n) (6-n.val)
    (prefixNet_topologicalKrullDim c h n).le
  have h10 : v 1 = v 0 := prefix_hyperplane_power_step c h 0 5
    (prefixNet_topologicalKrullDim c h 0).le (prefixNet_topologicalKrullDim c h 1)
  have h21 : v 2 = v 1 := prefix_hyperplane_power_step c h 1 4
    (prefixNet_topologicalKrullDim c h 1).le (prefixNet_topologicalKrullDim c h 2)
  have h32 : v 3 = v 2 := prefix_hyperplane_power_step c h 2 3
    (prefixNet_topologicalKrullDim c h 2).le (prefixNet_topologicalKrullDim c h 3)
  have h0 : v 0 = embeddedHyperplanePower (pluckerIdeal k) 6 (pluckerDimensionSix k).le :=
    embeddedHyperplanePower_congr (prefixNet_zero_ideal c) 6
      (prefixNet_topologicalKrullDim c h 0).le (pluckerDimensionSix k).le
  exact h32.trans (h21.trans (h10.trans h0))

/-- On any supplied smooth linear section the cube of the given polarization is the sixth
Plücker power on the true Grassmannian, all over the original field. -/
theorem suppliedSection_hyperplane_cube_eq_grassmann_sixth
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 9 1) (lin : LinearIndependent k L)
    (ker : j.ker = linearSectionIdeal k L) (sm : Smooth (j ≫ projToSpecCoeff k 9))
    (hd : topologicalKrullDim X = 3) :
    selfIntersectionNumber k (j ≫ projToSpecCoeff k 9) (𝟙 X) 3 hd.le (sectionTwist j 1) =
      selfIntersectionNumber k (grassmannStructure k) (𝟙 (pluckerIdeal k).subscheme) 6
        (pluckerDimensionSix k).le (sectionTwist (pluckerIdeal k).subschemeι 1) := by
  obtain ⟨c,h,e,triangle⟩ := suppliedSection_prefix j L lin ker sm hd
  let I := prefixIdeal c 3
  let s := j ≫ projToSpecCoeff k 9
  let t := I.subschemeι ≫ projToSpecCoeff k 9
  let H := sectionTwist I.subschemeι 1
  let pb := (Scheme.Modules.pullback e.hom).obj H
  letI := prefixIntegral c h 3
  letI : IsIntegral X := IsIntegral.of_isIso e.inv
  letI : Stacks.Ample.IsInvertibleModule X pb := isInvertible_pullbackObj e.hom H
  have above : e.hom ≫ t = s := by simp only [s,t,← Category.assoc,triangle,I]
  let pol : pb ≅ sectionTwist j 1 :=
    (Scheme.Modules.pullbackComp e.hom I.subschemeι).app (twistingSheaf _ 1) ≪≫
      (Scheme.Modules.pullbackCongr triangle).app (twistingSheaf _ 1)
  have swap := intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 hd.le
    (fun _ => sectionTwist j 1) (fun _ => pb) (fun _ => ⟨pol.symm⟩)
  have transport := intersectionNumber_pullback_of_isIso k s t e.hom above 3 hd
    (prefixNet_topologicalKrullDim c h 3).le (fun _ => H)
  exact swap.trans (transport.trans (prefixThree_cube_eq_grassmann_sixth c h))

/-- Assembly once the ambient Plücker degree has been evaluated. -/
theorem smoothDegreeFiveSectionStatement_of_grassmann_sixth
    (degree : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      embeddedHyperplanePower (pluckerIdeal k) 6 (pluckerDimensionSix k).le = 5) :
    SmoothDegreeFiveSectionStatement.{u} := by
  intro k _ _ _ X j _ L lin ker sm hd
  exact degreeFiveConclusion_of_supplied_cube j L lin ker sm hd
    ((suppliedSection_hyperplane_cube_eq_grassmann_sixth j L lin ker sm hd).trans (degree k))

end FanoThreefolds.PanelB
end
end

section
section
open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelB

/-- The given original-field, smooth, expected-dimensional linear section has
the prescribed cubic intersection, intrinsic canonical bundle, ample
anticanonical bundle, full integral Picard group, Picard number, and index. -/
theorem smoothDegreeFiveSectionStatement_proved : SmoothDegreeFiveSectionStatement.{u} := by
  apply smoothDegreeFiveSectionStatement_of_grassmann_sixth
  intro k _ _ _
  obtain ⟨d,h⟩ := Pentagon.GlobalSlice.plucker_sixth_over k
  exact h

/-- The invariants hold on any supplied smooth, expected-dimensional native Grassmannian section,
with its actual Plücker polarization over the coefficient field. -/
theorem smoothDegreeFive_nativeSection {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Grassmannian.schemeOverRing 3 5 (.of k)) [IsClosedImmersion f]
    (L : Fin 3 → polyGrading k 9 1) (ind : LinearIndependent k L)
    (h : f.ker = nativeSectionIdeal k L)
    (sm : Smooth (f ≫ (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom))
    (dim : topologicalKrullDim X = 3) : DegreeFiveConclusion (f ≫ Plucker.immersion k) := by
  apply smoothDegreeFiveSectionStatement_proved k X (f ≫ Plucker.immersion k) L ind
    (nativeSection_imageIdeal k f L h) _ dim
  simpa only [Category.assoc, Plucker.immersion_over] using sm

end FanoThreefolds.PanelB
end
end

