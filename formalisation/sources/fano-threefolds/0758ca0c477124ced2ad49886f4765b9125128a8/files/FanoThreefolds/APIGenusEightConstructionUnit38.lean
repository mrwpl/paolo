import FanoThreefolds.APIGenusEightConstructionUnit36
import FanoThreefolds.APIGenusEightConstructionUnit31
import FanoThreefolds.APIGenusEightConstructionUnit17
import FanoThreefolds.CubicNumericalPicard
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm

/-! Picard restriction along the smooth flag, and the resulting invariants on the
supplied section. Keep the three stages together to load the duality and
intersection libraries only once in a cold replay. -/

universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open scoped Stacks.SmallDerivedModel
@[instance_reducible] noncomputable local instance kodairaTensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {P : Scheme.{u}} (j : P ⟶ Plane k) [IsClosedImmersion j]

theorem positiveAmple (a : ℤ) (ha : 0 < a) : Stacks.Ample.IsAmple P (sectionTwist j a) := by
  let A := polyGrading k 14
  let S := Plane k
  let T := twistingSheaf A
  obtain ⟨mult⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf A (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 14) a
  letI (b : ℤ) : Stacks.Ample.IsInvertibleModule S (Stacks.Ample.tensorPowModule S (T 1) b) := Stacks.Ample.isInvertibleModule_tensorPowModule S (T 1) b
  have cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  have amp : Stacks.Ample.IsAmple S (Stacks.Ample.tensorPowModule S (T 1) a) := (congrArg (fun b : ℤ => Stacks.Ample.IsAmple S (Stacks.Ample.tensorPowModule S (T 1) b)) cast).mp (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple (X := S) (T 1) a.toNat (by omega) (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 14))
  apply (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).1
  exact isAmple_pullback_of_isFinite j (T a) (Scheme.Modules.isAmple_of_iso mult ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple S _).2 amp))

variable (s : P ⟶ Spec (.of k))
private noncomputable abbrev der (L : P.Modules) (i : ℤ) := Stacks.Duality.derivedCohomologyOverField s ((DerivedCategory.singleFunctor P.Modules 0).obj L) i
private noncomputable def derIso {F G : P.Modules} (e : F ≅ G) (q : ℤ) : der s F q ≅ der s G q :=
  (derivedGlobalSectionsOver s ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) q).mapIso ((DerivedCategory.singleFunctor P.Modules 0).mapIso e)

variable [CharZero k] [IsProjectiveVariety k s] [Smooth s] {d : ℕ} (hd : topologicalKrullDim P = d)
include hd in
private theorem negative (a : ℤ) (ha : 0 < a) (q : ℤ) (hq : q < d) : Subsingleton (der s (sheafDual (sectionTwist j a)) q) := by
  let L := sectionTwist j a
  have van := MMP.Mori.subsingleton_derivedCohomologyOverField_exteriorPower_tensor_dualSheaf_of_isAmple s ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) d hd L (positiveAmple j a ha) 0 q (by simpa using hq)
  let z : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials s) 0 ≅ SheafOfModules.unit P.ringCatSheaf := (SheafOfModules.algebras _ (Scheme.Hom.relativeDifferentials s)).exteriorPieceZeroIsoUnit
  let e := ((Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} P.sheaf).mapIso z).app (sheafDual L) ≪≫ Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor P.presheaf P.ringCatSheaf.2 _
  exact (derIso s e q).toLinearEquiv.toEquiv.subsingleton_congr.mp van

include hd in
theorem intermediate (gen : Function.Surjective (twistHom j)) (d4 : 4 ≤ d) (can : forms s d ≅ pol j (2-(d:ℤ))) : PicardIntermediateVanishing P := by
  intro A hA q q1 q3
  obtain ⟨a,ha⟩ := gen (P.picardClass A hA)
  obtain ⟨e⟩ := (P.picardClass_eq_iff _ _ _ _).1 ((twistHom_apply j a).symm.trans ha)
  have sub : Subsingleton (der s (sectionTwist j a) q) := by
    rcases lt_or_ge a 0 with neg | pos
    · let v := negative j s hd (-a) (by omega) q (by exact_mod_cast (show q < d by omega))
      let eqv : sectionTwist j a ≅ sheafDual (sectionTwist j (-a)) := Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf P.presheaf P.ringCatSheaf.2 _ _ (polMul j (-a) a 0 (by omega) ≪≫ polZero j)
      exact (derIso s eqv q).toLinearEquiv.toEquiv.subsingleton_congr.mpr v
    · let b : ℤ := a + d - 2
      have v := negative j s hd b (by dsimp [b]; omega) ((d : ℤ)-q) (by omega)
      let L := sectionTwist j b
      have dual := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor s ((MMP.Mori.isSmoothScheme_iff s).2 inferInstance) d hd L ((d : ℤ)-q)).mp v
      change Subsingleton (der s (forms s d ⊗ L) ((d : ℤ)-(d-q))) at dual
      rw [show (d : ℤ)-(d-q) = q by omega] at dual
      let f : forms s d ⊗ L ≅ sectionTwist j a := whiskerRightIso can L ≪≫ polMul j (2-d) b a (by dsimp [b]; omega)
      exact (derIso s f q).toLinearEquiv.toEquiv.subsingleton_congr.mp dual
  have sub' := (Stacks.Duality.cohomologyOverFieldLinearEquivDerivedCohomologyOverField k s (sectionTwist j a) q).toEquiv.subsingleton_congr.mpr sub
  have v : IsZero (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q).obj (sectionTwist j a)) := @ModuleCat.isZero_of_subsingleton _ _ _ sub'
  exact v.of_iso (((Stacks.Cohomology.sectionsFunctor P ⊤).rightDerived q).mapIso e.symm)
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame

namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_comp_apply)
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
variable {k : Type u} [Field k] [CharZero k]

private theorem lefStep {Z : Scheme.{u}} (j : Z ⟶ Plane k) [IsClosedImmersion j] [IsIntegral Z] (d : ℕ) (hd : 4 ≤ d+1) (l : Lin k) [Nonempty (stepIdeal j l).subscheme] [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 14)] [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 14)] (forms : hasForms j (d+1)) (gen : Function.Surjective (twistHom j)) : Function.Surjective (twistHom ((stepIdeal j l).subschemeι ≫ j)) := by
  let D := stepIdeal j l
  let s := j ≫ projToSpecCoeff k 14
  letI := embedded_projective j
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 14))
  letI : IsProperVariety k s := IsProperVariety.mk
  letI := SmoothOfRelativeDimension.smooth (d+1) s
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (d+1) s
  have reg := stepSection_regular j l (step_dimension_ne j l d)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := by
    rw [show D = _ from (stepSection_cut j l).symm]
    exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 reg
  let divIso := invertibleSheafIsoZeroSchemeOfIsRegularSection (pol j 1) (stepSection j l) reg ≪≫ eqToIso (congrArg Stacks.Divisors.divisorSheaf (stepSection_cut j l))
  have low : (3 : WithBot ℕ∞) ≤ topologicalKrullDim Z := by rw [dim]; exact_mod_cast (show 3 ≤ d+1 by omega)
  have surj := PanelB.section_cartier_picard_surjective s low D (Scheme.Modules.isAmple_of_iso divIso (polAmple j)) (intermediate j s dim gen hd forms.some)
  intro c
  obtain ⟨y,rfl⟩ := surj c
  obtain ⟨n,rfl⟩ := gen y
  exact ⟨n,pullbackPicardHom_comp_apply _ _ _⟩

/-- Use the named frozen ideal throughout the induction. The identification of
`rawGrass` with it is needed only once, at the chart-to-flag interface below. -/
theorem flag_picard {Z : Scheme.{u}} {j : Z ⟶ Plane k} {n : ℕ} (flag : LinearFlag (grassmannIdeal k) rowIdeal j n) : n ≤ 5 → Nonempty Z → Function.Surjective (twistHom j) := by
  induction flag with
  | base => exact fun _ _ => (ambient_picard_generator k).surjective
  | @step Y i n prev l hs ih =>
    intro bound ne
    letI := prev.closed
    letI : Nonempty (stepIdeal i l).subscheme := ne
    letI : Nonempty Y := ne.map (stepIdeal i l).subschemeι.base
    let d := 8-(n+1)
    have shift : 8-n = d+1 := by dsimp [d]; omega
    have h := prev.integral_forms (ambient_integral k) (ambient_smoothDim k) (canonical_negSix k) (by omega) ‹Nonempty Y›
    letI := h.1
    letI : SmoothOfRelativeDimension (d+1) (i ≫ projToSpecCoeff k 14) := shift ▸ prev.smoothDim (ambient_smoothDim k)
    letI : SmoothOfRelativeDimension d ((stepIdeal i l).subschemeι ≫ i ≫ projToSpecCoeff k 14) := hs
    exact lefStep i d (by dsimp [d]; omega) l (shift ▸ h.2) (ih (by omega) ‹Nonempty Y›)

variable [IsAlgClosed k] {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

theorem supplied_flag (L : Fin 5 → Lin k) (ker : j.ker = sectionIdeal k L) (sm : Smooth (j ≫ projToSpecCoeff k 14)) (dim : topologicalKrullDim X = 3) : ∃ (Y : Scheme.{u}) (i : Y ⟶ Plane k) (e : X ≅ Y), LinearFlag (grassmannIdeal k) rowIdeal i 5 ∧ e.hom ≫ i = j := by
  have ker' := ker.trans (cutIdeal_eq_sectionIdeal L).symm
  obtain ⟨Y,i,flag,hi⟩ := flag_of_regular L (chartRegular_of_expected j L ker' (d := 3) rfl sm dim.le)
  letI := flag.closed
  have h := hi.trans ker'.symm
  refine ⟨Y,i,sameImageIso j i h,?_,sameImageIso_fac j i h⟩
  rw [←rawGrass_eq k]
  exact flag

theorem supplied_geometry (L : Fin 5 → Lin k) (ker : j.ker = sectionIdeal k L) (sm : Smooth (j ≫ projToSpecCoeff k 14)) (dim : topologicalKrullDim X = 3) : IsProjectiveVariety k (j ≫ projToSpecCoeff k 14) ∧ IsIntegral X ∧ Nonempty (canonicalBundle (j ≫ projToSpecCoeff k 14) ≅ sectionTwist j (-1)) ∧ Function.Surjective (twistHom j) := by
  obtain ⟨Y,i,e,flag,tr⟩ := supplied_flag j L ker sm dim
  have ne : Nonempty X := not_isEmpty_iff.mp (fun h => by have b := (topologicalKrullDim_eq_bot_iff_isEmpty X).2 h; rw [dim] at b; exact WithBot.coe_ne_bot b)
  have ny := ne.map e.hom.base
  obtain ⟨integ,can⟩ := flag.integral_forms (ambient_integral k) (ambient_smoothDim k) (canonical_negSix k) (by decide) ny
  letI := integ
  letI : IsIntegral X := IsIntegral.of_isIso e.inv
  let q := i ≫ projToSpecCoeff k 14
  let p := j ≫ projToSpecCoeff k 14
  have sq : e.hom ≫ q = p ≫ 𝟙 _ := by rw [Category.comp_id,←Category.assoc,tr]
  let g := Scheme.Hom.relativeDifferentialFormsMap e.hom q p (𝟙 _) sq 3
  letI : IsIso g := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom q p (𝟙 _) sq 3
  have eqv : canonicalBundle q ≅ sectionTwist i (-1) := can.some
  refine ⟨embedded_projective j,inferInstance,⟨(asIso g).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso eqv ≪≫ (Scheme.Modules.pullbackComp e.hom i).app _ ≪≫ (Scheme.Modules.pullbackCongr tr).app _⟩,?_⟩
  intro z
  obtain ⟨a,ha⟩ := flag_picard flag (by decide) ny (pullbackPicardHom e.inv z)
  refine ⟨a,?_⟩
  change pullbackPicardHom j (Stacks.PicardUFD.twistPicardHom k 14 a) = z
  rw [←tr,pullbackPicardHom_comp_apply]
  change pullbackPicardHom e.hom (twistHom i a) = z
  rw [ha,←pullbackPicardHom_comp_apply,e.hom_inv_id,Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame

namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance assemblyTensor (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (j : X ⟶ Plane k) [IsClosedImmersion j]

theorem generator_and_number [IsIntegral X] (hd : topologicalKrullDim X = 3) (gen : Function.Surjective (twistHom j)) (inv : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (sectionTwist j 1)) : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass (sectionTwist j 1) inv)) ∧ MMP.Mori.picardNumber (j ≫ projToSpecCoeff k 14) = 1 := by
  let s := j ≫ projToSpecCoeff k 14
  let H := sectionTwist j 1
  let h := X.picardClass H inv
  have surj : Function.Surjective (zmultiplesHom X.picardGroup h) := by
    intro z
    obtain ⟨n,hn⟩ := gen z
    refine ⟨n,?_⟩
    change n • h = z
    rw [← show twistHom j 1 = h from twistHom_apply j 1]
    exact (DFunLike.congr_fun ((zmultiplesHom X.picardGroup).apply_symm_apply (twistHom j)) n).trans hn
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s hd
  let B := picardIntersection k s C.ι 1 C.dim_le
  let f := B.toLinearMap (fun _ => h) 0
  have val : B (fun _ => h) = C.degree k H := (picardIntersection_picardClass k s C.ι 1 C.dim_le (fun _ => H)).trans (intersectionNumber_one_eq_invertibleCurveDegree k s C.ι C.dim_le H)
  have pos : 0 < f h := by simpa [f,MultilinearMap.toLinearMap_apply,Function.update_eq_self,val] using (properCurve_degree_pos_of_ample s H C (twistAmple j))
  refine ⟨⟨?_,surj⟩,picardNumber_one_of_ample_picardGenerator s H C (twistAmple j) surj⟩
  intro n m eq
  change n • h = m • h at eq
  apply mul_right_cancel₀ pos.ne'
  simpa [map_zsmul,zsmul_eq_mul] using congrArg f eq

theorem model_of_cube (L : Fin 5 → Lin k) (ker : j.ker = sectionIdeal k L) (sm : Smooth (j ≫ projToSpecCoeff k 14)) (hd : topologicalKrullDim X = 3) (cube : selfIntersectionNumber k (j ≫ projToSpecCoeff k 14) (𝟙 X) 3 hd.le (sectionTwist j 1) = 14) : ModelConclusion j := by
  obtain ⟨proj,integ,⟨can⟩,sur⟩ := supplied_geometry j L ker sm hd
  letI := integ
  let s := j ≫ projToSpecCoeff k 14
  let H := sectionTwist j 1
  let W := canonicalBundle s
  let A := sheafDual W
  let prod : W ⊗ H ≅ 𝟙_ X.Modules := whiskerRightIso can H ≪≫ polMul j (-1) 1 0 (by decide) ≪≫ polZero j
  let anti : A ≅ H := (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 W H prod).symm
  letI (a : ℤ) : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (sectionTwist j a) := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (twistInv j a)
  letI hw := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 can.symm).toAlgebraicGeometry
  letI hA := (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.2 anti.symm).toAlgebraicGeometry
  letI : IsProper s := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 14))
  have h := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 (twistInv j 1)
  obtain ⟨gen,rho⟩ := generator_and_number j hd sur h
  have vol : selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 14 := (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 hd.le (fun _ => A) (fun _ => H) (fun _ => ⟨anti⟩)).trans cube
  have same := (X.picardClass_eq_iff A H ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 hA) h).2 ⟨anti⟩
  refine ⟨proj,sm,integ,hd,inferInstance,twistInv j 1,hw,hA,⟨can⟩,⟨anti⟩,twistAmple j,Scheme.Modules.isAmple_of_iso anti.symm (twistAmple j),cube,vol,?_,h,gen,rho,?_⟩
  · intro g; rw [vol]; omega
  · refine ⟨⟨by decide,X.picardClass H h,same.trans (one_zsmul _).symm⟩,?_⟩
    rintro n ⟨_,c,root⟩
    obtain ⟨m,hm⟩ := gen.2 c
    change m • X.picardClass H h = c at hm
    apply Int.le_of_dvd (by decide : 0 < (1 : ℤ))
    refine ⟨m,gen.1 ?_⟩
    change (1 : ℤ) • X.picardClass H h = (n*m) • X.picardClass H h
    rw [one_zsmul,mul_zsmul,hm,←root,same]

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
