import FanoThreefolds.QuarticAuxiliaryPicard
import FanoThreefolds.CubicGeometry
import FanoThreefolds.CubicTransport
import FanoThreefolds.CubicAdjunction
import FanoThreefolds.RecognitionGeometryEuler
import FanoThreefolds.QuadricsNumericsPolynomial
import FanoThreefolds.PanelETarget
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth
import FanoThreefolds.CubicNumericalPicard
import FanoThreefolds.CubicPicardRestriction

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

/-- The zero scheme of a nonzero quartic has exactly the ground field as its
global functions, hence it is connected and nonempty. -/
theorem quarticEquation_connected {k : Type u} [Field k] (F : polyGrading k 4 4)
    (hF : F.val ≠ 0) : ConnectedSpace (quarticAuxiliaryIdeal F).subscheme := by
  let D := quarticAuxiliaryIdeal F
  let s := D.subschemeι ≫ projToSpecCoeff k 4
  obtain ⟨e⟩ := nonempty_structureSheafCohomologyIsoTwistCohomologyZero k 4 0 4
    D.subschemeι F hF D.ker_subschemeι
    (isZero_twistCohomology k 4 _ 0 (by omega)) (isZero_twistCohomology k 4 _ 1 (by omega))
  have rank : Module.finrank k (cohomologyOverField k s (_root_.SheafOfModules.unit D.subscheme.ringCatSheaf) 0) = 1 :=
    ((structureSheafCohomologyIsoCohomologyOverField k s 0).symm ≪≫ e ≪≫
      twistCohomologyZeroIsoCoeff k 4).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  letI : Algebra k Γ(D.subscheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  letI := isIso_globalSections_of_finrank_eq_one s
    ((finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans rank)
  exact connectedSpace_of_isIso_globalSections k s

/-- A smooth quartic equation in polynomial projective four-space cuts out a
projective integral variety of dimension three over its coefficient field. -/
theorem quarticEquation_geometry {k : Type u} [Field k] (F : polyGrading k 4 4)
    (hF : F.val ≠ 0) (hs : Smooth ((quarticAuxiliaryIdeal F).subschemeι ≫ projToSpecCoeff k 4)) :
    let D := quarticAuxiliaryIdeal F
    IsProjectiveVariety k (D.subschemeι ≫ projToSpecCoeff k 4) ∧ topologicalKrullDim D.subscheme = 3 := by
  let D := quarticAuxiliaryIdeal F
  let p := projToSpecCoeff k 4
  let s := D.subschemeι ≫ p
  letI : Smooth s := hs
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  letI : IsProper s := inferInstanceAs (IsProper (D.subschemeι ≫ p))
  letI : ConnectedSpace D.subscheme := quarticEquation_connected F hF
  letI : IsIntegral D.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s
  letI : IsVariety k s := {}
  let e := (polynomialComparison k 4).iso
  have e_base : e.hom ≫ p = (projectiveSpaceOver 4 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 4).toBase
  have proj : IsProjectiveVariety k s :=
    (isProjectiveVariety_iff k s).2 ⟨inferInstance,
      ⟨4, D.subschemeι ≫ e.inv, inferInstance, by
        rw [Category.assoc, ← e_base, e.inv_hom_id_assoc]⟩⟩
  letI : SmoothOfRelativeDimension 4 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 4
  letI : Smooth p := SmoothOfRelativeDimension.smooth 4 p
  have pDim : RelativeDimension p 4 :=
    relativeDimension_of_open_square (𝟙 _) p p (𝟙 _) (by simp) fun x =>
      fiberDimensionAt_eq_of_smoothOfRelativeDimension p 4 x
  have sDim : RelativeDimension s 3 :=
    relativeDimension_of_isRelativeEffectiveCartierDivisor p 3 pDim D
      ⟨quarticAuxiliary_cartier F hF, inferInstanceAs (Flat s)⟩
  exact ⟨proj, topologicalKrullDim_eq_of_relativeDimension s sDim⟩

/-- A closed immersion with kernel D identifies its supplied source with D over the ambient scheme. -/
theorem presentation_of_kernel {X P : Scheme.{u}} (j : X ⟶ P) [IsClosedImmersion j]
    (D : P.IdealSheafData) (eqn : j.ker = D) :
    ∃ e : X ≅ D.subscheme, e.hom ≫ D.subschemeι = j := by
  have h : D.subschemeι.ker = j.ker := D.ker_subschemeι.trans eqn.symm
  let g := IsClosedImmersion.lift D.subschemeι j h.le
  letI : IsIso g := IsClosedImmersion.isIso_lift _ _ h
  exact ⟨asIso g, IsClosedImmersion.lift_fac _ _ _⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf twistNegTensorIsoUnit)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

@[instance_reducible] noncomputable local instance quarticAdjunctionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem quarticConormal {k : Type u} [Field k] (F : polyGrading k 4 4) (hF : F.val ≠ 0) :
    let i := (quarticAuxiliaryIdeal F).subschemeι
    Nonempty ((Stacks.ConormalSequenceRight.conormalShortComplex i (projToSpecCoeff k 4)).X₁ ≅
      restrictedTwist i (-4)) := by
  let G := polyGrading k 4
  let P := AlgebraicGeometry.Proj G
  let T : ℤ → P.Modules := twistingSheaf G
  let cover := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (T n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G cover n
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  let g := degreeSection G 4 F
  let t := Stacks.PresheafOfModules.sectionOfTop (T 4).val g
  have ht : t.eval (Opposite.op ⊤) = g := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) (T 4) t
    (ht.trans_ne (Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 4 4 F hF))
  change Nonempty ((Stacks.ConormalSequenceRight.conormalShortComplex
    (zeroScheme P (T 4) g).subschemeι (projToSpecCoeff k 4)).X₁ ≅
    (Scheme.Modules.pullback (zeroScheme P (T 4) g).subschemeι).obj (T (-4)))
  rw [← ht]
  exact ⟨conormalShortComplexX₁ZeroSchemeIso P (T 4) t (T (-4))
    (twistNegTensorIsoUnit G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 5) k) 4)
    reg (projToSpecCoeff k 4)⟩

/-- Adjunction for the closed quartic: pull back the fourth exterior form of P⁴
and cancel the conormal O(−4) to obtain the actual canonical line O(−1). -/
theorem quarticEquation_canonicalTwist {k : Type u} [Field k] (F : polyGrading k 4 4)
    (hF : F.val ≠ 0) (hs : Smooth ((quarticAuxiliaryIdeal F).subschemeι ≫ projToSpecCoeff k 4)) :
    let i := (quarticAuxiliaryIdeal F).subschemeι
    Nonempty (canonicalBundle (i ≫ projToSpecCoeff k 4) ≅ restrictedTwist i (-1)) := by
  let D := quarticAuxiliaryIdeal F
  let i := D.subschemeι
  let p := projToSpecCoeff k 4
  let s := i ≫ p
  let T := restrictedTwist i
  let W := canonicalBundle s
  obtain ⟨proj,dim⟩ := quarticEquation_geometry F hF hs
  letI : MMP.Mori.IsVariety k s := proj.toIsVariety
  letI : Smooth s := hs
  letI : SmoothOfRelativeDimension 4 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 4
  letI : SmoothOfRelativeDimension 3 (i ≫ p) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  obtain ⟨conormal⟩ := quarticConormal F hF
  let adj : T (-5) ≅ T (-4) ⊗ W :=
    ((Scheme.Modules.pullback i).mapIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 4)).symm ≪≫
      Stacks.Conormal.pullbackExteriorPowerIsoConormalTensor i p 2 ≪≫ whiskerRightIso conormal W
  let cancel : T 4 ⊗ T (-4) ≅ 𝟙_ D.subscheme.Modules :=
    restrictedTwistProduct i 4 (-4) 0 (by decide) ≪≫ restrictedTwistZero i
  exact ⟨(λ_ W).symm ≪≫ whiskerRightIso cancel.symm W ≪≫ α_ (T 4) (T (-4)) W ≪≫
    whiskerLeftIso (T 4) adj.symm ≪≫ restrictedTwistProduct i 4 (-5) (-1) (by decide)⟩

/-- The dual of the third relative forms is the supplied restricted hyperplane. -/
noncomputable def quarticAnticanonicalHyperplane {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (w : canonicalBundle (j ≫ projToSpecCoeff k 4) ≅ restrictedTwist j (-1)) :
    sheafDual (canonicalBundle (j ≫ projToSpecCoeff k 4)) ≅ restrictedTwist j 1 := by
  let W := canonicalBundle (j ≫ projToSpecCoeff k 4)
  let H := restrictedTwist j 1
  let prod : W ⊗ H ≅ 𝟙_ X.Modules := whiskerRightIso w H ≪≫
    restrictedTwistProduct j (-1) 1 0 (by decide) ≪≫ restrictedTwistZero j
  exact (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 W H prod).symm

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds.PanelE

/-- On the quartic zero scheme the hypersurface exact sequence expresses every sufficiently
negative twist by two top-cohomology dimensions on ambient projective four-space. -/
private theorem quarticNegativeEuler {k : Type u} [Field k]
    (F : polyGrading k 4 4) (hF : F.val ≠ 0) (m : ℕ) :
    embeddedTwistEuler (quarticAuxiliaryIdeal F).subschemeι (-((m + 2 : ℕ) : ℤ)) =
      (((m + 1).choose 4 : ℕ) : ℤ) - (((m + 5).choose 4 : ℕ) : ℤ) := by
  change embeddedTwistEuler (fourSpaceEquationIdeal F).subschemeι _ = _
  rw [equationTwistEuler_sub F hF,
    show -((m + 2 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) = -(((m + 4) + 2 : ℕ) : ℤ) by omega,
    fourSpace_inverseTwist_euler k m, fourSpace_inverseTwist_euler k (m + 4)]

/-- The cube of the actual hyperplane is six times the cubic coefficient of its
Euler polynomial. Four consecutive negative twists have third difference four. -/
theorem quarticEquation_hyperplaneCube {k : Type u} [Field k] (F : polyGrading k 4 4)
    (hF : F.val ≠ 0) (hd : topologicalKrullDim (quarticAuxiliaryIdeal F).subscheme = 3)
    [Stacks.Ample.IsInvertibleModule _ (restrictedTwist (quarticAuxiliaryIdeal F).subschemeι 1)] :
    let i := (quarticAuxiliaryIdeal F).subschemeι
    selfIntersectionNumber k (i ≫ projToSpecCoeff k 4) (𝟙 _) 3 hd.le (restrictedTwist i 1) = 4 := by
  let D := quarticAuxiliaryIdeal F
  let i := D.subschemeι
  let s := i ≫ projToSpecCoeff k 4
  let H := restrictedTwist i 1
  obtain ⟨p, deg, vals, lead⟩ := tensorEulerPolynomialWithDegree s 3 hd H
  have nd : p.natDegree ≤ 3 := Polynomial.natDegree_le_iff_degree_le.mpr deg
  have expandP (x : ℚ) :
      p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 + p.coeff 3*x^3 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4) x]
    simp [Finset.sum_range_succ]
  have val (n : ℤ) : p.eval (n : ℚ) = (embeddedTwistEuler i n : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower D.subscheme.presheaf D.subscheme.ringCatSheaf.2 H n
    let iso : N ≅ restrictedTwist i n :=
      Stacks.PowerFamilyBridge.tensorPowerModuleIso D.subscheme H n ≪≫
        (restrictedTwistIsoPolarizationPower i H (Iso.refl _) n).symm
    exact (vals n).trans (congrArg (fun z : ℤ => (z : ℚ))
      (@eulerCharacteristic_eq_of_iso k _ D.subscheme s _ N (restrictedTwist i n)
        (SheafOfModules.isCoherent_of_isInvertible k s N) (embeddedTwist_coherent i n) iso))
  have sample (m : ℕ) := (expandP ((-((m + 2 : ℕ) : ℤ)) : ℚ)).symm.trans
    ((val (-((m + 2 : ℕ) : ℤ))).trans (congrArg (fun z : ℤ => (z : ℚ)) (quarticNegativeEuler F hF m)))
  have e0 := sample 0
  have e1 := sample 1
  have e2 := sample 2
  have e3 := sample 3
  norm_num [Nat.choose] at e0 e1 e2 e3
  have cube : (selfIntersectionNumber k s (𝟙 D.subscheme) 3 hd.le H : ℚ) = 4 := by
    norm_num [Nat.factorial] at lead
    linarith only [lead,e0,e1,e2,e3]
  exact_mod_cast cube

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

/-- The sum of the fourth powers of the five coordinates, over the supplied field. -/
noncomputable def fermatQuarticEquation (k : Type u) [Field k] : polyGrading k 4 4 :=
  ⟨∑ i : Fin 5, X i ^ 4, (mem_homogeneousSubmodule _ _).2
    (IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X k i).pow 4)⟩

private theorem pderiv_fermatQuartic (k : Type u) [Field k] (j : Fin 5) :
    pderiv j (fermatQuarticEquation k).val = 4 * X j ^ 3 := by
  classical
  change pderiv j (∑ i : Fin 5, X i ^ 4) = _
  rw [map_sum]
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, Finset.sum_ite_eq']

/-- The Fermat equation is nonzero and its actual projective zero scheme is smooth.
Its five partial derivatives generate an ideal containing a power of each coordinate. -/
theorem fermatQuarticEquation_smooth (k : Type u) [Field k] [CharZero k] :
    (fermatQuarticEquation k).val ≠ 0 ∧
    Smooth ((quarticAuxiliaryIdeal (fermatQuarticEquation k)).subschemeι ≫ projToSpecCoeff k 4) := by
  let F := fermatQuarticEquation k
  have nz : F.val ≠ 0 := by
    intro hz
    have h := pderiv_fermatQuartic k (0 : Fin 5)
    change pderiv 0 F.val = _ at h
    rw [hz, map_zero] at h
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ (X_ne_zero (R := k) (0 : Fin 5)))) h.symm
  refine ⟨nz, Stacks.ProjectiveChart.smooth_of_ker_eq_zeroScheme F
    (quarticAuxiliaryIdeal F).subschemeι (Scheme.IdealSheafData.ker_subschemeι _) ?_⟩
  intro j
  refine ⟨3, ?_⟩
  have h4 : (4 : k) ≠ 0 := by norm_num
  have hX : X j ^ 3 = C (4 : k)⁻¹ * pderiv j F.val := by
    rw [show pderiv j F.val = 4 * X j ^ 3 from pderiv_fermatQuartic k j, ← mul_assoc,
      ← (map_ofNat (C : k →+* MvPolynomial (Fin 5) k) 4), ← C_mul, inv_mul_cancel₀ h4,
      C_1, one_mul]
  rw [hX]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem smoothQuarticThreefoldExistenceStatement_proved : SmoothQuarticThreefoldExistenceStatement.{u} := by
  intro k _ _ _
  let F := fermatQuarticEquation k
  obtain ⟨nz,sm⟩ := fermatQuarticEquation_smooth k
  exact ⟨F, rfl, nz, (quarticEquation_connected F nz).toNonempty, sm⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

/-- Pullback to the supplied source is surjective on Picard groups: use the
quartic extension theorem on the actual zero scheme, then its presentation over P⁴. -/
private theorem quarticPicardRestriction {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (F : polyGrading k 4 4) (hF : F.val ≠ 0) (e : X ≅ (quarticAuxiliaryIdeal F).subscheme)
    (triangle : e.hom ≫ (quarticAuxiliaryIdeal F).subschemeι = j) :
    Function.Surjective (pullbackPicardHom j) := by
  rw [← triangle, Stacks.SheafOfModules.pullbackPicardHom_comp]
  exact (Stacks.SheafOfModules.picardGroupAddEquivOfIso e).symm.surjective.comp
    (quarticAuxiliary_picardSurjective F hF)

private theorem quarticHyperplaneInfiniteOrder {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (hd : topologicalKrullDim X = 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4) :
    Function.Injective (zmultiplesHom X.picardGroup (X.picardClass H hH)) := by
  classical
  let c := X.picardClass H hH
  let B := picardIntersection k s (𝟙 X) 3 hd.le
  let f := B.toLinearMap (fun _ => c) 0
  have cube' : B (fun _ => c) = 4 :=
    (picardIntersection_picardClass k s (𝟙 X) 3 hd.le (fun _ => H)).trans cube
  have hc : f c = 4 := by
    simpa [f, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using cube'
  intro m n h
  change m • c = n • c at h
  have eq : m * 4 = n * 4 := by
    simpa [map_zsmul, hc, zsmul_eq_mul] using congrArg f h
  omega

/-- The smooth quartic equation supplies all the intrinsic and numerical Fano
invariants on the original closed immersion over the original field. -/
theorem smoothQuarticThreefoldStatement_proved : SmoothQuarticThreefoldStatement.{u} := by
  classical
  intro k _ _ _ X j _ F hF hJ hs
  let D := quarticAuxiliaryIdeal F
  let i := D.subschemeι
  let p := projToSpecCoeff k 4
  let s := j ≫ p
  let t := i ≫ p
  obtain ⟨e, he⟩ := presentation_of_kernel j D hJ
  have triangle : e.hom ≫ i = j := he
  have base : e.hom ≫ t = s := by
    change e.hom ≫ i ≫ p = j ≫ p
    rw [← Category.assoc, triangle]
  letI : Smooth s := hs
  have ht : Smooth t := by
    have inverse : e.inv ≫ s = t := by rw [← base, e.inv_hom_id_assoc]
    rw [← inverse]
    infer_instance
  obtain ⟨projD,dimD⟩ := quarticEquation_geometry F hF ht
  obtain ⟨projX,intX,dimX⟩ := threefoldGeometryOverIso e s t base projD dimD
  letI : IsProjectiveVariety k s := projX
  letI : MMP.Mori.IsVariety k s := projX.toIsVariety
  letI : IsIntegral X := intX
  letI : IsProper s := isProper_of_isProjectiveMorphism s projX.isProjective
  letI : IsProper t := isProper_of_isProjectiveMorphism t projD.isProjective
  let H := restrictedTwist j 1
  let W := canonicalBundle s
  let A := sheafDual W
  obtain ⟨wd⟩ := quarticEquation_canonicalTwist F hF ht
  have square : e.hom ≫ t = s ≫ 𝟙 _ := by simpa using base
  let dw := Scheme.Hom.relativeDifferentialFormsMap e.hom t s (𝟙 _) square 3
  letI : IsIso dw := Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom t s (𝟙 _) square 3
  let wx : W ≅ restrictedTwist j (-1) :=
    (asIso dw).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso wd ≪≫ restrictedTwistOverIso e i j triangle (-1)
  let isoAH := quarticAnticanonicalHyperplane j wx
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let O1 : P.Modules := twistingSheaf (polyGrading k 4) 1
  letI : Stacks.Ample.IsInvertibleModule P O1 :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) 1
  letI hi : Stacks.Ample.IsInvertibleModule X H := isInvertible_pullbackObj j O1
  letI : Stacks.Ample.IsInvertibleModule D.subscheme (restrictedTwist i 1) := isInvertible_pullbackObj i O1
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dimX
  letI wi : Stacks.Ample.IsInvertibleModule X W := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI ai : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dimX
  let hp := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 hi
  let ap := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 ai
  have ampH := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion j O1
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P O1).2 (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 4))
  have ampA : Scheme.Modules.IsAmple X A := Scheme.Modules.isAmple_of_iso isoAH.symm ampH
  have cube : selfIntersectionNumber k s (𝟙 X) 3 dimX.le H = 4 :=
    (hyperplaneCubeOverIso e i j triangle dimX dimD).trans (quarticEquation_hyperplaneCube F hF dimD)
  have vol : selfIntersectionNumber k s (𝟙 X) 3 dimX.le A = 4 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dimX.le
      (fun _ => A) (fun _ => H) (fun _ => ⟨isoAH⟩)).trans cube
  have cls : X.picardClass A ap = X.picardClass H hp := (X.picardClass_eq_iff A H ap hp).2 ⟨isoAH⟩
  have gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hp)) :=
    ⟨quarticHyperplaneInfiniteOrder s dimX H cube,
     (surjective_restrictedHyperplane_iff_surjective_pullbackPicardHom j hp).2
       (quarticPicardRestriction j F hF e triangle)⟩
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s dimX
  refine ⟨projX,hs,intX,dimX,inferInstanceAs (IsProper s),hi,wi,ai,⟨wx⟩,⟨isoAH⟩,
    ampH,ampA,cube,vol,hp,gen,picardNumber_one_of_ample_picardGenerator s H C ampH gen.2,?_⟩
  refine ⟨⟨by decide, X.picardClass H hp, cls.trans (one_zsmul _).symm⟩, ?_⟩
  rintro n ⟨_,L,root⟩
  obtain ⟨m, hm⟩ := gen.surjective L
  change m • X.picardClass H hp = L at hm
  apply Int.le_of_dvd (by decide : 0 < (1 : ℤ))
  refine ⟨m,gen.injective ?_⟩
  change (1 : ℤ) • X.picardClass H hp = (n*m) • X.picardClass H hp
  rw [one_zsmul, mul_zsmul, hm, ← root, cls]

end FanoThreefolds.PanelE

end
