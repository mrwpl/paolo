import FanoThreefolds.PanelEGenusTwoSexticTarget
import FanoThreefolds.DoubleSolidCanonical
import FanoThreefolds.PanelEDoubleQuadricGeometry
import FanoThreefolds.PanelBEmbeddingQuadrics
import FanoThreefolds.PanelEDoubleQuadricRamification
import FanoThreefolds.PanelERamificationPicard
import FanoThreefolds.CubicGeometry
import FanoThreefolds.PanelEGenusTwoSexticModel

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.ProjectiveSpace.Cohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra sexticLineInvertible doubleSolidTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

theorem sexticCartier {k : Type u} [Field k] (F : polyGrading k 3 6)
    (hF : F.val ≠ 0) : Stacks.Divisors.IsEffectiveCartierDivisor (sexticIdeal F) := by
  let P := DoubleSolidBase k
  let L := doubleSolidTwist k 6
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k 6)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero L (degreeSection (polyGrading k 3) 6 F)
    (degreeSection_ne_zero k 3 6 F hF)

set_option maxRecDepth 6000 in
/-- On the affine chart with equation (t^2=a), smoothness of the branch
makes the quotient by (a) regular, and the Cartier property makes (a) a
nonzerodivisor. The quadratic root ring is therefore regular. -/
theorem sexticSmoothOfBranch {k : Type u} [Field k] [CharZero k]
    (F : polyGrading k 3 6) (hF : F.val ≠ 0) (hs : IsSmoothSexticBranch F) (agree : SexticBranchIdealAgreement F) :
    Smooth (sexticDoubleProjection F ≫ projToSpecCoeff k 3) := by
  let P := DoubleSolidBase k
  let D := sexticIdeal F
  let π := sexticDoubleProjection F
  let p := projToSpecCoeff k 3
  let N := sexticLine k
  let σ := sexticPairing F
  letI : SmoothOfRelativeDimension 3 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Smooth p := SmoothOfRelativeDimension.smooth (n := 3) (f := p)
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : Smooth (D.subschemeι ≫ p) := hs
  letI : IsFinite π := MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide)
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ
  have regP := isRegular_of_smooth_over_field p
  have regD := isRegular_of_smooth_over_field (D.subschemeι ≫ p)
  have hD := sexticCartier F hF
  have eqD : MMP.Mori.zeroSchemeIdeal N 2 σ = D := agree
  apply smooth_of_isRegular_over_perfectField
  intro z
  obtain ⟨U, hz, a, φ, hφ, _, hker, hbranch⟩ := MMP.Mori.exists_cyclicCover_chart N 2 σ (π z)
  refine ⟨⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩, hz, ?_⟩
  have ideal : D.ideal U = Ideal.span {a} :=
    (doubleSolid_affineIdealEq (P := P) eqD.symm U).trans hbranch
  letI : IsRegularRing Γ(P, U.1) := ((isRegular_tfae_cover P).out 1 2 rfl rfl).mp regP U
  have nonzero := Stacks.Divisors.Eta.mem_nonZeroDivisors_of_ideal_eq_span D hD U ideal
  have regular : IsRegularRing (Γ(P, U.1) ⧸ Ideal.span {a}) := by
    rw [← ideal]
    exact Abhyankar.isRegularRing_quotient_ideal D
      (((isRegular_tfae D.subscheme).out 1 2 rfl rfl).mp regD).2 U
  let ρ : k →+* Γ(P, U.1) := (P.presheaf.map (homOfLE le_top).op).hom.comp
    ((p.app ⊤).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have unit : IsUnit (2 : Γ(P, U.1)) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : k) ≠ 0)).map ρ
  letI : IsRegularRing (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a)) :=
    Stacks.CyclicCover.isRegularRing_adjoinRoot a (by decide : (2 : ℕ) ≠ 0) unit nonzero regular
  exact IsRegularRing.of_ringEquiv (R := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a))
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ) :
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a) ≃+* Γ(SexticDoubleCover F, π ⁻¹ᵁ U.1))

theorem sexticConnectedOfAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (F : polyGrading k 3 6) (alg : HasSexticPushforwardAlgebra π F) :
    ConnectedSpace X := by
  let N := sexticLine k
  letI : Subsingleton Γ(N, ⊤) := doubleSolidBase_negative_sections k (-3) (by decide)
  obtain ⟨i, bij, _⟩ := alg
  have hi : ∀ n : Γ(N, ⊤), doubleCoverSectionFunction π i ⊤ n = 0 := by
    intro n
    rw [Subsingleton.elim n 0]
    exact map_zero _
  have hπ : Function.Bijective (π.app (⊤ : (DoubleSolidBase k).Opens)) := by
    constructor
    · intro a b eq
      have same : (a, (0 : Γ(N, ⊤))) = (b, 0) :=
        (bij ⊤).1 (by simpa only [hi, add_zero] using eq)
      exact congrArg Prod.fst same
    · intro y
      obtain ⟨⟨a,n⟩, eql⟩ := (bij ⊤).2 y
      exact ⟨a, by simpa only [hi, add_zero] using eql⟩
  let p := projToSpecCoeff k 3
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_coeffToGlobalSections k 3)
  letI : IsIso π.appTop := (ConcreteCategory.isIso_iff_bijective _).2 hπ
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ p).appTop) := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    infer_instance
  exact connectedSpace_of_isIso_globalSections k (π ≫ p)

theorem sexticCoverGeometry {k : Type u} [Field k] [CharZero k]
    (F : polyGrading k 3 6) (hF : F.val ≠ 0) (hs : IsSmoothSexticBranch F) (agree : SexticBranchIdealAgreement F) :
    let π := sexticDoubleProjection F
    let p := projToSpecCoeff k 3
    IsProjectiveVariety k (π ≫ p) ∧ Smooth (π ≫ p) ∧ IsIntegral (SexticDoubleCover F) ∧
      topologicalKrullDim (SexticDoubleCover F) = 3 ∧
      Scheme.Modules.IsAmple (SexticDoubleCover F) ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 1)) := by
  intro π p
  let P := DoubleSolidBase k
  let Z := SexticDoubleCover F
  let N := sexticLine k
  let σ := sexticPairing F
  letI : Smooth (π ≫ p) := sexticSmoothOfBranch F hF hs agree
  letI : IsFinite π := MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide)
  letI : Surjective π := MMP.Mori.surjective_cyclicCoverToBase N 2 σ (by decide)
  letI : ConnectedSpace Z := sexticConnectedOfAlgebra π F (sexticNativeAlgebra F)
  letI : IsIntegral Z := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (π ≫ p)
  letI : IsVariety k (π ≫ p) := {}
  let e := (polynomialComparison k 3).iso
  have hbase : e.hom ≫ p = (projectiveSpaceOver 3 (Spec (.of k)) ↘ Spec (.of k)) :=
    (polynomialComparison k 3).toBase
  have hp : IsProjectiveMorphism p := ⟨3, e.inv, inferInstance,
    by rw [← hbase, e.inv_hom_id_assoc]⟩
  have ample := Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 3
  have hπ := isProjectiveMorphism_of_isFinite π (doubleSolidTwist k 1) ample
  have dimP : topologicalKrullDim P = 3 := by
    simpa only [Nat.card_fin, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat] using
      Stacks.ProjectiveSpace.topologicalKrullDim_proj k (Fin 4)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 (doubleSolidTwist k 1) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k 1)
  exact ⟨(isProjectiveVariety_iff k _).2 ⟨inferInstance, hπ.comp hp⟩, inferInstance,
    inferInstance, (topologicalKrullDim_eq_of_isFinite_of_isDominant π).trans dimP,
    isAmple_pullback_of_isFinite π _ ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P _).2 ample)⟩


private noncomputable local instance solidRankBiproducts (X : Scheme.{u}) : HasBinaryBiproducts X.Modules :=
  HasBinaryBiproducts.of_hasBinaryProducts
theorem sexticRankTwo {k : Type u} [Field k] (F : polyGrading k 3 6) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (sexticDoubleProjection F) 2 := by
  let P := DoubleSolidBase k
  let O : P.Modules := _root_.SheafOfModules.unit P.ringCatSheaf
  let N := sexticLine k
  let σ := sexticPairing F
  let π := sexticDoubleProjection F
  have hO := (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one O).1
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ O).1
      (Stacks.SheafOfModules.isInvertible_unit P.presheaf P.ringCatIsSheaf))
  have hN := (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one N).1
    (sexticLineInvertible k)
  have hr := Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
    (ShortComplex.mk (biprod.inl : O ⟶ O ⊞ N) (biprod.snd : O ⊞ N ⟶ N) (by simp))
    (ShortComplex.Splitting.ofHasBinaryBiproduct O N).shortExact 1 1 hO hN
  exact (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff π 2).2
    ⟨MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ,
    Stacks.StrictTransformFittingRank.isFiniteLocallyFreeOfRank_of_iso
      (doubleCoverPushforwardIso N σ).symm 2 hr⟩

/-- The degree-two finite projection multiplies the actual hyperplane cube of P³ by two. -/
theorem sexticCube {k : Type u} [Field k] (F : polyGrading k 3 6)
    [IsIntegral (SexticDoubleCover F)] [IsProper (sexticDoubleProjection F ≫ projToSpecCoeff k 3)]
    (dim : topologicalKrullDim (SexticDoubleCover F) = 3) :
    selfIntersectionNumber k (sexticDoubleProjection F ≫ projToSpecCoeff k 3) (𝟙 _) 3 dim.le
      ((Scheme.Modules.pullback (sexticDoubleProjection F)).obj (doubleSolidTwist k 1)) = 2 := by
  let P := DoubleSolidBase k
  let N := sexticLine k
  let π := sexticDoubleProjection F
  let p := projToSpecCoeff k 3
  let σ := sexticPairing F
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : IsFinite π := MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide)
  letI : Surjective π := MMP.Mori.surjective_cyclicCoverToBase N 2 σ (by decide)
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := sexticRankTwo F
  have pdim : topologicalKrullDim P = 3 :=
    Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 4) (by decide)
  have deg := Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank π 2
  calc
    _ = (degreeOver π : ℤ) * selfIntersectionNumber k p (𝟙 _) 3 pdim.le (doubleSolidTwist k 1) :=
      selfIntersectionNumber_pullback_of_isDominant k (π ≫ p) p π rfl 3 dim pdim _
    _ = 2 := by rw [← deg, doubleSolidBase_hyperplaneCube k pdim]; decide


end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology
universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra doubleSolidTwistInvertible sexticLineInvertible
attribute [local instance] doubleSolidPullTwist_invertible recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

@[instance_reducible] private noncomputable local instance sexticTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

noncomputable def sexticTwistPushforward {k : Type u} [Field k]
    (F : polyGrading k 3 6) (n : ℤ) :
    let π := sexticDoubleProjection F
    (Scheme.Modules.pushforward π).obj (doubleSolidPullTwist π n) ≅
      doubleSolidTwist k n ⊞ doubleSolidTwist k (n-3) := by
  intro π
  let N := doubleSolidTwist k (-3)
  let σ := sexticPairing F
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ
  simpa only [show (-3 : ℤ) + n = n - 3 by omega] using
    doubleSolidPushforwardTwistIso π (-3) n (doubleCoverPushforwardIso N σ)

/-- The affine projection and its direct-image splitting compute the actual
cohomology vector spaces over the coefficient field. -/
theorem sexticTwistCohomology {k : Type u} [Field k] (F : polyGrading k 3 6) (n : ℤ) (q : ℕ) :
    let π := sexticDoubleProjection F
    let p := projToSpecCoeff k 3
    Nonempty (cohomologyOverField k (π ≫ p) (doubleSolidPullTwist π n) q ≃ₗ[k]
      cohomologyOverField k p (doubleSolidTwist k n) q × cohomologyOverField k p (doubleSolidTwist k (n-3)) q) := by
  intro π p
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase (doubleSolidTwist k (-3)) 2 (sexticPairing F)
  let L := doubleSolidPullTwist π n
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible (SexticDoubleCover F).presheaf
      (SexticDoubleCover F).ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidPullTwist_invertible π n)
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  obtain ⟨sum⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k p
    (doubleSolidTwist k n) (doubleSolidTwist k (n-3)) q
  exact ⟨((cohomologyOverFieldPushforwardIsoOfIsAffineHom k π p L q ≪≫
    cohomologyOverFieldIso k p (sexticTwistPushforward F n) q).toLinearEquiv).trans sum⟩

private theorem sexticBaseTopRank (k : Type u) [Field k] (d : ℤ) :
    Module.finrank k (cohomologyOverField k (projToSpecCoeff k 3) (doubleSolidTwist k d) 3) =
      Module.finrank k (cohomologyOverField k (projToSpecCoeff k 3) (doubleSolidTwist k (-d-4)) 0) := by
  have h (a : ℤ) (q : ℕ) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 (doubleSolidTwist k a) q).toLinearEquiv.finrank_eq
  rw [h, h]
  have hi := (serreTwistCohomology k 2 d).degreeTop.toLinearEquiv.finrank_eq
  have lo := (serreTwistCohomology k 2 (-d-4)).degreeZero.toLinearEquiv.finrank_eq
  exact hi.trans (Subspace.dual_finrank_eq.trans lo.symm)

/-- The direct-image splitting and the residue pairing on projective space match top
cohomology of the complementary twist with ordinary sections, for all integral twists. -/
theorem sexticTopReflection {k : Type u} [Field k] (F : polyGrading k 3 6) (n : ℤ) :
    let π := sexticDoubleProjection F
    let s := π ≫ projToSpecCoeff k 3
    Module.finrank k (cohomologyOverField k s (doubleSolidPullTwist π (-(n+1))) 3) =
      Module.finrank k (cohomologyOverField k s (doubleSolidPullTwist π n) 0) := by
  intro π s
  let p := projToSpecCoeff k 3
  let B := doubleSolidTwist k
  letI (i : ℤ) : (B i).IsCoherent := AlgebraicGeometry.ProjectiveSpectrum.Proj.isCoherent_twistingSheaf_polyGrading k 3 i
  letI (i : ℤ) (q : ℕ) := finiteDimensional_cohomologyOverField_of_isProper k p (B i) q
  obtain ⟨e₃⟩ := sexticTwistCohomology F (-(n+1)) 3
  obtain ⟨e₀⟩ := sexticTwistCohomology F n 0
  rw [e₃.finrank_eq, e₀.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    sexticBaseTopRank k (-(n+1)), sexticBaseTopRank k (-(n+1)-3)]
  rw [show - -(n+1)-4 = n-3 by omega, show - (-(n+1)-3)-4 = n by omega, add_comm]

theorem sexticCanonical {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (F : polyGrading k 3 6)
    [proj : IsProjectiveVariety k (sexticDoubleProjection F ≫ projToSpecCoeff k 3)]
    [Smooth (sexticDoubleProjection F ≫ projToSpecCoeff k 3)]
    [IsProper (sexticDoubleProjection F ≫ projToSpecCoeff k 3)] [IsIntegral (SexticDoubleCover F)]
    (d : topologicalKrullDim (SexticDoubleCover F) = 3)
    (ample : Scheme.Modules.IsAmple (SexticDoubleCover F) (doubleSolidPullTwist (sexticDoubleProjection F) 1)) :
    Nonempty (canonicalBundle (sexticDoubleProjection F ≫ projToSpecCoeff k 3) ≅
      doubleSolidPullTwist (sexticDoubleProjection F) (-1)) := by
  classical
  let X := SexticDoubleCover F
  let π := sexticDoubleProjection F
  let q := projToSpecCoeff k 3
  let s := π ≫ q
  let T := doubleSolidPullTwist π
  let H := T 1
  let w := canonicalBundle s
  let A := w ⊗ H
  letI : MMP.Mori.IsVariety k s := proj.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 d
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : Stacks.Ample.IsInvertibleModule X A := (Stacks.SheafOfModules.isInvertible_schemeTensor X w H
    (Stacks.RelativeVeryAmple.stacksIsInvertible X w) (Stacks.RelativeVeryAmple.stacksIsInvertible X H)).toAlgebraicGeometry
  let O := doubleCoverStructure X
  letI : Stacks.Ample.IsInvertibleModule X O := (Stacks.SheafOfModules.isInvertible_unit X.presheaf X.ringCatIsSheaf).toAlgebraicGeometry
  let cancel (a : ℤ) : T a ⊗ T (-a) ≅ 𝟙_ X.Modules :=
    doubleSolidPullTwistProduct π a (-a) 0 (by omega) ≪≫ doubleSolidPullTwistZero π
  let dual (a : ℤ) : T (-a) ≅ sheafDual (T a) :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 (T a) (T (-a)) (cancel a)
  have reflectH := sexticTopReflection F
  have one : Module.finrank k (globalSectionsOverField k s A) = 1 := by
    rw [finrank_globalSectionsOverField]
    exact (recognitionSerreTopRank s d H (dual 1) (Iso.refl A)).symm.trans
      ((reflectH 0).trans ((finrank_cohomologyOverField_eq_of_iso k s (doubleSolidPullTwistZero π) 0).trans
        (recognitionConstantRank s)))
  letI : Nontrivial (globalSectionsOverField k s A) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : globalSectionsOverField k s A)
  let t := Stacks.SheafOfModules.sectionsOfTop A v
  let φ : O ⟶ A := A.unitHomEquiv.symm t
  letI : Mono φ := isRegularSection_of_eval_top_ne_zero A t
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top A v).trans_ne hv)
  letI : IsIso φ := iso_lineMap_of_twist_ranks s H O A ample φ (by
    intro n E
    let a : ℤ := (n : ℤ) + 1
    let p : E ≅ T n := (PanelB.polynomialPullbackTwistPower π H (Iso.refl H) (n : ℤ)).symm
    let vTwist : w ⊗ T a ≅ A ⊗ E := whiskerLeftIso w (doubleSolidPullTwistProduct π 1 n a (by dsimp [a]; omega)).symm ≪≫
      (α_ w H (T n)).symm ≪≫ whiskerLeftIso A p.symm
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
    exact (finrank_cohomologyOverField_eq_of_iso k s ((λ_ E) ≪≫ p) 0).trans
      ((reflectH n).symm.trans (recognitionSerreTopRank s d (T a) (dual a) vTwist)))

  exact ⟨(ρ_ w).symm ≪≫ whiskerLeftIso w (cancel 1).symm ≪≫ (α_ w H (T (-1))).symm ≪≫
    whiskerRightIso (asIso φ).symm (T (-1)) ≪≫ λ_ (T (-1))⟩

noncomputable def sexticAnticanonical {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k)
    (can : canonicalBundle (π ≫ projToSpecCoeff k 3) ≅ doubleSolidPullTwist π (-1)) :
    sheafDual (canonicalBundle (π ≫ projToSpecCoeff k 3)) ≅ doubleSolidPullTwist π 1 :=
  (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 _ _
    (whiskerRightIso can (doubleSolidPullTwist π 1) ≪≫
      doubleSolidPullTwistProduct π (-1) 1 0 (by decide) ≪≫ doubleSolidPullTwistZero π)).symm

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra sexticLineInvertible

private local instance sexticProjectionAffine {k : Type u} [Field k] (F : polyGrading k 3 6) :
    IsAffineHom (sexticDoubleProjection F) :=
  MMP.Mori.isAffineHom_cyclicCoverToBase (sexticLine k) 2 (sexticPairing F)

/-- In the finite flat double cover the reduced inverse image of a reduced Cartier branch
is locally cut by the root, the scheme-theoretic inverse image by its square. -/
theorem sexticRamificationCharts {k : Type u} [Field k] (F : polyGrading k 3 6)
    (hF : F.val ≠ 0) (agree : SexticBranchIdealAgreement F)
    [IsReduced (sexticIdeal F).subscheme] (x : DoubleSolidBase k) :
    let D := sexticIdeal F
    let M := D.comap (sexticDoubleProjection F)
    let R := M.radical
    ∃ (U : (DoubleSolidBase k).affineOpens) (_ : x ∈ U.1),
      let V : (SexticDoubleCover F).affineOpens :=
        ⟨sexticDoubleProjection F ⁻¹ᵁ U.1, U.2.preimage (sexticDoubleProjection F)⟩
      ∃ z : Γ(SexticDoubleCover F,V.1), IsRegular z ∧ R.ideal V = Ideal.span {z} ∧
        M.ideal V = (R.ideal V)^2 ∧
        ∃ e : Γ(DoubleSolidBase k,U.1) ⧸ D.ideal U ≃+* Γ(SexticDoubleCover F,V.1) ⧸ R.ideal V,
          ∀ a : Γ(DoubleSolidBase k,U.1), e (Ideal.Quotient.mk _ a) =
            Ideal.Quotient.mk _ ((sexticDoubleProjection F).app U.1 a) := by
  intro D M R
  let X := SexticDoubleCover F
  let Q := DoubleSolidBase k
  let π := sexticDoubleProjection F
  obtain ⟨U,hx,a,φ,sur,hC,ker,hbranch⟩ := MMP.Mori.exists_cyclicCover_chart (sexticLine k) 2 (sexticPairing F) x
  have ideal : D.ideal U = Ideal.span {a} := (doubleSolid_affineIdealEq (P := Q) agree.symm U).trans hbranch
  refine ⟨U,hx,?_⟩
  intro V
  have hD : Stacks.Divisors.IsEffectiveCartierDivisor D := sexticCartier F hF
  have reg := Stacks.Divisors.Eta.mem_nonZeroDivisors_of_ideal_eq_span D hD U ideal
  have red : (Ideal.span {a}).IsRadical := by
    rw [← ideal, Ideal.isRadical_iff_quotient_reduced]
    exact isReduced_of_injective (D.subschemeObjIso U).inv.hom (ConcreteCategory.bijective_of_isIso (D.subschemeObjIso U).inv).1
  obtain ⟨regular,power,rad,e,ev⟩ := quadric_ramification_chart a φ sur ker reg red
  let z := φ Polynomial.X
  have fac : M.ideal V = Ideal.span {z^2} := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE D π U V le_rfl, Scheme.Hom.appLE_eq_app, ideal,
      Ideal.map_span, Set.image_singleton, ← hC, RingHom.comp_apply, power]
  have radIdeal : R.ideal V = Ideal.span {z} := by change (M.ideal V).radical = _; rw [fac,rad]
  have square : M.ideal V = (R.ideal V)^2 := by rw [fac,radIdeal,Ideal.span_singleton_pow]
  refine ⟨z,regular,radIdeal,square,(Ideal.quotEquivOfEq ideal).trans (e.trans (Ideal.quotEquivOfEq radIdeal.symm)),?_⟩
  intro c
  calc
    _ = (Ideal.quotEquivOfEq radIdeal.symm) (e (Ideal.Quotient.mk (Ideal.span {a}) c)) :=
      congrArg (fun v => (Ideal.quotEquivOfEq radIdeal.symm) (e v)) (Ideal.quotEquivOfEq_mk ideal c)
    _ = (Ideal.quotEquivOfEq radIdeal.symm) (Ideal.Quotient.mk (Ideal.span {z}) (φ (C c))) :=
      congrArg (Ideal.quotEquivOfEq radIdeal.symm) (ev c)
    _ = Ideal.Quotient.mk (R.ideal V) (φ (C c)) := Ideal.quotEquivOfEq_mk radIdeal.symm _
    _ = _ := congrArg (Ideal.Quotient.mk (R.ideal V)) (RingHom.congr_fun hC c)

/-- A map of closed schemes over an affine cover is an isomorphism if the given affine
quotient isomorphisms carry every base function to its actual pullback. -/
theorem isIso_ramification_map_of_quotient_charts {X Q : Scheme.{u}} (π : X ⟶ Q) [IsAffineHom π]
    (D : Q.IdealSheafData) (R : X.IdealSheafData) (G : R.subscheme ⟶ D.subscheme)
    (triangle : G ≫ D.subschemeι = R.subschemeι ≫ π)
    (chart : ∀ x : Q, ∃ (U : Q.affineOpens) (_ : x ∈ U.1),
      let V : X.affineOpens := ⟨π ⁻¹ᵁ U.1,U.2.preimage π⟩
      ∃ e : Γ(Q,U.1) ⧸ D.ideal U ≃+* Γ(X,V.1) ⧸ R.ideal V,
        ∀ a : Γ(Q,U.1), e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (π.app U.1 a)) : IsIso G := by
  classical
  choose U mem qIso onConstant using chart
  letI : IsAffineHom (G ≫ D.subschemeι) := by rw [triangle]; infer_instance
  letI : IsAffineHom G := IsAffineHom.of_comp G D.subschemeι
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun x => D.subschemeι ⁻¹ᵁ (U x).1) (eq_top_iff.2 fun y _ =>
      Opens.mem_iSup.2 ⟨_,mem (D.subschemeι y)⟩)
  intro x
  change IsIso _
  rw [isIso_morphismRestrict_iff_isIso_app _ ((U x).2.preimage _), ConcreteCategory.isIso_iff_bijective]
  let V : X.affineOpens := ⟨π ⁻¹ᵁ (U x).1,(U x).2.preimage π⟩
  let eD := D.subschemeObjIso (U x)
  let eR := R.subschemeObjIso V
  have fD (a : Γ(Q,(U x).1)) : D.subschemeι.app (U x).1 a = eD.inv (Ideal.Quotient.mk _ a) := by
    rw [Scheme.IdealSheafData.subschemeι_app]; rfl
  have fR (a : Γ(X,V.1)) : R.subschemeι.app V.1 a = eR.inv (Ideal.Quotient.mk _ a) := by
    erw [Scheme.IdealSheafData.subschemeι_app R V]; rfl
  have eq := Scheme.Hom.congr_app triangle (U x).1
  rw [Scheme.Hom.comp_app,Scheme.Hom.comp_app] at eq
  obtain ⟨hW,comp⟩ : ∃ hW, ∀ a, G.app (D.subschemeι ⁻¹ᵁ (U x).1) (D.subschemeι.app (U x).1 a) =
      R.subscheme.presheaf.map (eqToHom hW).op (R.subschemeι.app V.1 (π.app (U x).1 a)) :=
    ⟨_,fun a => ConcreteCategory.congr_hom eq a⟩
  let c := R.subscheme.presheaf.map (eqToHom hW).op
  have cover : Function.Surjective (D.subschemeι.app (U x).1) := by
    intro y
    obtain ⟨a,rfl⟩ := (ConcreteCategory.bijective_of_isIso eD.inv).2 y
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨v,fD v⟩
  have fn : (G.app (D.subschemeι ⁻¹ᵁ (U x).1) : _ → _) =
      fun y => c (eR.inv (qIso x (eD.hom y))) := by
    funext y
    obtain ⟨v,rfl⟩ := cover y
    rw [comp,fR,fD]
    have h (b) : eD.hom (eD.inv b) = b := ConcreteCategory.congr_hom eD.inv_hom_id b
    rw [h,onConstant]
  rw [fn]
  exact (ConcreteCategory.bijective_of_isIso c).comp
    ((ConcreteCategory.bijective_of_isIso eR.inv).comp
      ((qIso x).bijective.comp (ConcreteCategory.bijective_of_isIso eD.hom)))

/-- The actual branch base change is the first thickening of the ramification
divisor, and the induced reduction map to the branch is an isomorphism. -/
theorem sexticRamification {k : Type u} [Field k] (F : polyGrading k 3 6)
    (hF : F.val ≠ 0) (agree : SexticBranchIdealAgreement F)
    [IsReduced (sexticIdeal F).subscheme] :
    let D := sexticIdeal F
    let M := D.comap (sexticDoubleProjection F)
    let R := M.radical
    let z := Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.le_radical M)
    let f := Scheme.IdealSheafData.subschemeMap M D (sexticDoubleProjection F) (D.le_map_comap _)
    Stacks.Divisors.IsEffectiveCartierDivisor R ∧ M = R^2 ∧ IsIso (z ≫ f) := by
  intro D M R z f
  classical
  let X := SexticDoubleCover F
  let Q := DoubleSolidBase k
  let π := sexticDoubleProjection F
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase (sexticLine k) 2 (sexticPairing F)
  choose U hx r reg rIdeal square e ev using sexticRamificationCharts F hF agree
  let V : Q → X.affineOpens := fun x => ⟨π ⁻¹ᵁ (U x).1,(U x).2.preimage π⟩
  have cover : ⨆ x : Q, (V x).1 = ⊤ :=
    eq_top_iff.2 fun y _ => Opens.mem_iSup.2 ⟨π y,hx (π y)⟩
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor R :=
    Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen R fun y =>
      ⟨(V (π y)).1,(V (π y)).2,hx (π y),r (π y),reg (π y),rIdeal (π y)⟩
  refine ⟨cart,Scheme.IdealSheafData.ext_of_iSup_eq_top V cover (fun x => ?_),?_⟩
  · exact (square x).trans (show (R^2).ideal (V x) = (R.ideal (V x))^2 from
      Submodule.toSubMulAction_inj.mp rfl).symm
  · apply isIso_ramification_map_of_quotient_charts π D R (z ≫ f)
    · dsimp [z,f]
      rw [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, Scheme.IdealSheafData.inclusion_subschemeι_assoc]
    · intro x
      exact ⟨U x,hx x,e x,ev x⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)
open FanoThreefolds.PanelB.DegreeBound
universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra doubleSolidTwistInvertible sexticLineInvertible
attribute [local instance] doubleSolidPullTwist_invertible recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- The sextic has the same global constants as projective three-space. -/
theorem sexticBranchConnected {k : Type u} [Field k] (F : polyGrading k 3 6) (hF : F.val ≠ 0) :
    ConnectedSpace (sexticIdeal F).subscheme := by
  let J := sexticIdeal F
  let s := J.subschemeι ≫ projToSpecCoeff k 3
  obtain ⟨e⟩ := nonempty_structureSheafCohomologyIsoTwistCohomologyZero k 3 0 6
    J.subschemeι F hF (Scheme.IdealSheafData.ker_subschemeι J)
    (isZero_twistCohomology k 3 _ 0 (by omega))
    (isZero_twistCohomology k 3 _ 1 (by omega))
  have hzero : Module.finrank k
      (cohomologyOverField k s (SheafOfModules.unit J.subscheme.ringCatSheaf) 0) = 1 :=
    ((structureSheafCohomologyIsoCohomologyOverField k s 0).symm ≪≫ e ≪≫
      twistCohomologyZeroIsoCoeff k 3).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  letI : Algebra k Γ(J.subscheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom.toAlgebra
  have hglobal : Module.finrank k Γ(J.subscheme, ⊤) = 1 :=
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k s).symm.trans hzero
  letI := isIso_globalSections_of_finrank_eq_one s hglobal
  exact connectedSpace_of_isIso_globalSections k s

/-- The reduced inverse image of the smooth literal sextic is ample: twice it
is the pullback of the actual sextic Cartier divisor. -/
theorem sexticRamificationAmple {k : Type u} [Field k] (F : polyGrading k 3 6) (hF : F.val ≠ 0)
    {X : Scheme.{u}} (π : X ⟶ DoubleSolidBase k) [Flat π]
    (R : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor R]
    (square : (sexticIdeal F).comap π = R^2) (amp : Scheme.Modules.IsAmple X (doubleSolidPullTwist π 1)) :
    Scheme.Modules.IsAmple X (Stacks.Divisors.divisorSheaf R) := by
  let Q := DoubleSolidBase k
  let D := sexticIdeal F
  let L := Stacks.Divisors.divisorSheaf R
  let H := doubleSolidPullTwist π 1
  let T := doubleSolidTwist k 6
  let b := degreeSection (polyGrading k 3) 6 F
  let t := Stacks.PresheafOfModules.sectionOfTop T.val b
  have ht : t.eval (op ⊤) = b := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  letI : IsIntegral Q := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  have reg := isRegularSection_of_eval_top_ne_zero (X := Q) T t (ht.trans_ne (degreeSection_ne_zero k 3 6 F hF))
  let lineD : T ≅ Stacks.Divisors.divisorSheaf D :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection T t reg ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf (congrArg (zeroScheme Q T) ht))
  let P := Stacks.Ample.tensorPowModule X L 2
  letI hL : Stacks.Ample.IsInvertibleModule X L := Stacks.Divisors.isInvertible_divisorSheaf R
  letI hP : Stacks.Ample.IsInvertibleModule X P := Stacks.Ample.isInvertibleModule_tensorPowModule X L 2
  letI hD : Stacks.Divisors.IsEffectiveCartierDivisor D := sexticCartier F hF
  letI : Stacks.Divisors.IsPullbackDefined π D := Stacks.Divisors.isPullbackDefined_of_flat π D hD
  let line : doubleSolidPullTwist π 6 ≅ Stacks.Divisors.divisorSheaf (R^2) :=
    (Scheme.Modules.pullback π).mapIso lineD ≪≫ Stacks.Divisors.invertibleSheafPullbackIso π D ≪≫
      eqToIso (congrArg Stacks.Divisors.divisorSheaf square)
  have c : X.picardClass P hP = Stacks.Divisors.picardClass (R^2) :=
    (PanelB.DegreeBound.amplePower_picardClass L 2).trans (Stacks.Divisors.picardClass_pow R 2).symm
  letI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X H 6) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X H 6
  let e : P ≅ Stacks.Ample.tensorPowModule X H 6 :=
    ((X.picardClass_eq_iff _ _ _ _).1 c).some ≪≫ line.symm ≪≫
      PanelB.polynomialPullbackTwistPower π H (Iso.refl H) 6
  have ample6 := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 6 (by decide)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 amp)
  exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).2
    ((Stacks.AmplePowers.isAmple_tensorPowModule_iff L 2 (by decide)).2
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).1
        (Scheme.Modules.isAmple_of_iso e.symm ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2 ample6))))

theorem sexticGreatestRootOne {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X ≤ 3)
    (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dim A = 2) :
    IsGreatest {n : ℤ | 0 < n ∧ ∃ L : X.picardGroup, X.picardClass A
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv) = n • L} 1 := by
  refine ⟨⟨by decide, _, (one_zsmul _).symm⟩, ?_⟩
  rintro n ⟨npos,c,root⟩
  obtain ⟨L,i,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  letI : Stacks.Ample.IsInvertibleModule X L := i.toAlgebraicGeometry
  have divides : n^3 ∣ (2:ℤ) := ⟨selfIntersectionNumber k s (𝟙 X) 3 dim L,
    vol.symm.trans (cube_of_picardClass_eq_zsmul s dim A L n root)⟩
  have le := Int.le_of_dvd (by decide : 0 < (2:ℤ)) divides
  by_contra! bad
  have h : (2:ℤ) ≤ n := by omega
  exact (by decide : ¬ (2:ℤ)^3 ≤ 2) ((pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) h 3).trans le)

theorem sexticPicardOfTwiceInHyperplane {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] [IsProper s] [IsIntegral X]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [h : Stacks.Ample.IsInvertibleModule X H]
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H) (fano : Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)))
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 2)
    (twice : ∀ c : X.picardGroup, ∃ n : ℤ, (2:ℤ) • c = n • X.picardClass H h) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧ MMP.Mori.picardNumber s = 1 := by
  let h0 := X.picardClass H h
  let P := picardIntersection k s (𝟙 X) 3 dim.le
  have scl (n : ℤ) (c : X.picardGroup) :
      P (fun _ => n • c) = n ^ 3 * P (fun _ => c) := by
    simpa using P.map_smul_univ (fun _ => n) (fun _ => c)
  have h0cube : P (fun _ => h0) = 2 := (picardIntersection_picardClass k s (𝟙 X) 3 dim.le (fun _ => H)).trans vol
  have sur : Function.Surjective (zmultiplesHom X.picardGroup h0) := by
    intro c
    obtain ⟨n,hn⟩ := twice c
    have eq : (2:ℤ)^3 * P (fun _ => c) = n^3 * 2 := (scl 2 c).symm.trans
      ((congrArg (fun a : X.picardGroup => P (fun _ => a)) hn).trans ((scl n h0).trans (by rw [h0cube])))
    have evenCube : (2:ℤ) ∣ n^3 := ⟨2 * P (fun _ => c), by nlinarith [eq]⟩
    obtain ⟨m,hm⟩ := (Int.prime_two.dvd_of_dvd_pow evenCube)
    refine ⟨m,?_⟩
    change m • h0 = c
    apply eq_of_sub_eq_zero
    apply fano_picard_numerical_kernel s dim fano
    intro C
    let δ := curvePicardDegree s C
    change δ (m • h0 - c) = 0
    have killed : (2 : ℤ) • (m • h0 - c) = 0 := by
      rw [zsmul_sub, ← mul_zsmul, ← hm, ← hn, sub_self]
    have addZero := congrArg δ killed
    change δ ((2 : ℤ) • (m • h0 - c)) = δ 0 at addZero
    rw [map_zero, map_zsmul, two_zsmul] at addZero
    omega
  exact doubleSolid_picard_of_generates s dim H ample vol h sur

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)
universe u

namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra sexticLineInvertible doubleSolidTwistInvertible
attribute [local instance] doubleSolidPullTwist_invertible Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- All intrinsic invariants of the native sextic double solid, using the equality of its
cyclic-algebra branch and the literal homogeneous zero scheme. -/
theorem sexticInvariants {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (F : polyGrading k 3 6) (nz : F.val ≠ 0) (smoothB : IsSmoothSexticBranch F)
    (agree : SexticBranchIdealAgreement F) : SexticDoubleSolidConclusion (sexticDoubleProjection F) := by
  classical
  let X := SexticDoubleCover F
  let Q := DoubleSolidBase k
  let π := sexticDoubleProjection F
  let q := projToSpecCoeff k 3
  let s := π ≫ q
  let H := doubleSolidPullTwist π 1
  let w := canonicalBundle s
  let A := sheafDual w
  let D := sexticIdeal F
  let M := D.comap π
  let R := M.radical
  let z := Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.le_radical M)
  let f := Scheme.IdealSheafData.subschemeMap M D π (D.le_map_comap π)
  letI : IsFinite π := MMP.Mori.isFinite_cyclicCoverToBase (sexticLine k) 2 (sexticPairing F) (by decide)
  letI : Flat π := MMP.Mori.flat_cyclicCoverToBase (sexticLine k) 2 (sexticPairing F) (by decide)
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := sexticRankTwo F
  obtain ⟨proj,sm,intX,d,amp⟩ := sexticCoverGeometry F nz smoothB agree
  letI : IsProjectiveVariety k s := proj
  letI : Smooth s := sm
  letI : IsIntegral X := intX
  letI : IsProper s := by dsimp [s]; infer_instance
  letI : MMP.Mori.IsVariety k s := proj.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 d
  letI hH : Stacks.Ample.IsInvertibleModule X H := doubleSolidPullTwist_invertible π 1
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI ha : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  obtain ⟨wx⟩ := sexticCanonical F d amp
  let ah : A ≅ H := sexticAnticanonical π wx
  have ampA : Scheme.Modules.IsAmple X A := Scheme.Modules.isAmple_of_iso ah.symm amp
  have volH := sexticCube F d
  have volA : selfIntersectionNumber k s (𝟙 X) 3 d.le A = 2 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 d.le (fun _ => A) (fun _ => H) (fun _ => ⟨ah⟩)).trans volH
  letI : Smooth (D.subschemeι ≫ q) := smoothB
  letI : ConnectedSpace D.subscheme := sexticBranchConnected F nz
  letI : IsIntegral D.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (D.subschemeι ≫ q)
  obtain ⟨cart,square,iso⟩ := sexticRamification F nz agree
  letI : Stacks.Divisors.IsEffectiveCartierDivisor R := cart
  letI : IsIso (z ≫ f) := iso
  have ampR := sexticRamificationAmple F nz π R square amp
  have neR : Nonempty R.subscheme := ⟨(asIso (z ≫ f)).inv (Classical.choice (inferInstance : Nonempty D.subscheme))⟩
  have small (I : X.IdealSheafData) (eq : I = R^2) (h : I ≤ R) :
      Function.Injective (pullbackPicardHom (Scheme.IdealSheafData.inclusion h)) := by
    subst I
    exact RamificationPicard.injective_ramificationFirstThickening s d R ampR h
  have left : Function.Injective (pullbackPicardHom (z ≫ M.subschemeι)) := by
    rw [show z ≫ M.subschemeι = R.subschemeι from
      Scheme.IdealSheafData.inclusion_subschemeι (Scheme.IdealSheafData.le_radical M)]
    exact RamificationPicard.injective_ramificationRestriction s d R ampR neR
  let cH := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 hH
  let cB := Stacks.PicardUFD.isInvertible_twistingSheaf k 3 1
  let tw := Stacks.PicardUFD.twistPicardHom k 3
  have gen (n : ℤ) : tw n = n • Q.picardClass (doubleSolidTwist k 1) cB := by
    calc
      tw n = tw (n • (1 : ℤ)) := by simp only [zsmul_eq_mul,Int.cast_id,mul_one]
      _ = n • tw 1 := map_zsmul _ _ _
      _ = _ := rfl
  have pullH : pullbackPicardHom π (Q.picardClass (doubleSolidTwist k 1) cB) = X.picardClass H cH :=
    pullbackPicardHom_picardClass π (doubleSolidTwist k 1) cB
  have twice (c : X.picardGroup) : ∃ n : ℤ, (2:ℤ) • c = n • X.picardClass H cH := by
    obtain ⟨n,hn⟩ := Stacks.PicardUFD.twistPicardHom_surjective_general k 3 (quadricNorm π c)
    change tw n = quadricNorm π c at hn
    refine ⟨n,(twice_eq_pull_norm_of_ramification π M.subschemeι f D.subschemeι z
      (Stacks.Bertini.isPullback_subschemeι_comap D π)
      (small M square (Scheme.IdealSheafData.le_radical M)) left c).trans ?_⟩
    rw [← hn, gen, map_zsmul, pullH]
  obtain ⟨genH,rho⟩ := sexticPicardOfTwiceInHyperplane s d H amp ampA volH twice
  exact ⟨proj,sm,intX,d,inferInstance,hH,hw,ha,⟨wx⟩,⟨ah⟩,amp,ampA,volH,volA,cH,genH,rho,
    sexticGreatestRootOne s d.le A volA⟩

theorem genusTwoConstructionOfBranchAgreement
    (agree : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (F : polyGrading k 3 6),
       F.val ≠ 0 → SexticBranchIdealAgreement F) : GenusTwoConstructionStatement.{u} := by
  intro k _ _ _ F nz sm
  have a := agree k F nz
  exact ⟨MMP.Mori.isFinite_cyclicCoverToBase (sexticLine k) 2 (sexticPairing F) (by decide),
    MMP.Mori.flat_cyclicCoverToBase (sexticLine k) 2 (sexticPairing F) (by decide),
    sexticRankTwo F,a,sexticNativeAlgebra F,sexticInvariants F nz sm a⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE

/-- Every supplied smooth sextic branch gives a rank-one, exact-index-one double solid. -/
theorem genusTwoConstructionStatement_proved : GenusTwoConstructionStatement.{u} :=
  genusTwoConstructionOfBranchAgreement (fun _ _ _ _ F nz => sexticBranchIdealAgreement F nz)

end FanoThreefolds.PanelE

end
