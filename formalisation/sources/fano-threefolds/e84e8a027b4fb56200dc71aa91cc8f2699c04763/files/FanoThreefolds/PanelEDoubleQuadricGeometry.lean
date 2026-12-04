import FanoThreefolds.PanelEDoubleQuadricTarget
import FanoThreefolds.DoubleCoverAlgebraIdentification
import FanoThreefolds.DoubleSolidCoverInvariants
import FanoThreefolds.DoubleSolidConstructionBranch
import StacksFrontier.AlgebraicGeometry.RelativeSpec.AlgebraSheafIsomorphism
import FanoThreefolds.PanelGQuadricNumbers
import FanoThreefolds.DoubleSolidCanonical
import FanoThreefolds.RecognitionGeometryEquation
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.GlobalFunctions
import FanoThreefolds.PanelBRestartBoundCombined
import FanoThreefolds.PanelGRankOneTarget

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AffineAlgebraEquivalence (pushforwardAlgebra isQuasicoherent_pushforwardAlgebra)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

variable {k : Type u} [Field k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
  (b : Γ(restrictedTwist j 4, ⊤)) (π : X ⟶ Q)

attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

/-- The algebra identification identifies the supplied finite morphism with the actual
quadratic cyclic cover over its quadric. -/
theorem doubleQuadricIso [IsAffineHom π] (alg : HasDoubleQuadricAlgebra j π b) :
    ∃ e : X ≅ DoubleQuadricCover j b, e.hom ≫ doubleQuadricProjection j b = π := by
  let p := doubleQuadricProjection j b
  letI : IsAffineHom p := MMP.Mori.isAffineHom_cyclicCoverToBase _ _ _
  let B := pushforwardAlgebra p
  letI : Stacks.RelativeSpec.AlgebraSheaf.IsQuasicoherent B := isQuasicoherent_pushforwardAlgebra p
  obtain ⟨h⟩ := alg
  let e := relativeSpecOverIsoOfAlgebraIso π B h ≪≫
    (relativeSpecOverIsoOfAlgebraIso p B (Iso.refl _)).symm
  exact ⟨(Over.forget _).mapIso e, Over.w e.hom⟩

/-- Underlying module of the supplied cover's pushforward, including fibres over the branch. -/
noncomputable def doubleQuadricPushforward (alg : HasDoubleQuadricAlgebra j π b) :
    (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ≅ doubleCoverStructure Q ⊞ restrictedTwist j (-2) :=
  Stacks.RelativeSpec.AlgebraSheaf.underlyingModuleIso alg.some ≪≫
    doubleCoverPushforwardIso (restrictedTwist j (-2)) (doubleQuadricPairing j b)

/-- The rank is measured on the direct image over the original base. -/
theorem doubleQuadricRankTwo [IsAffineHom π] (alg : HasDoubleQuadricAlgebra j π b) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := by
  let O := doubleCoverStructure Q
  let N := restrictedTwist j (-2)
  have hO := (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one O).1
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ O).1
      (Stacks.SheafOfModules.isInvertible_unit Q.presheaf Q.ringCatIsSheaf))
  have hN := (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one N).1
    (doubleQuadricCyclicInvertible j (-2))
  have rank := Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
    (ShortComplex.mk (biprod.inl : O ⟶ O ⊞ N) (biprod.snd : O ⊞ N ⟶ N) (by simp))
    (ShortComplex.Splitting.ofHasBinaryBiproduct O N).shortExact 1 1 hO hN
  exact (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff π 2).2
    ⟨inferInstance, Stacks.StrictTransformFittingRank.isFiniteLocallyFreeOfRank_of_iso
      (doubleQuadricPushforward j b π alg).symm 2 rank⟩

set_option maxRecDepth 6000 in
/-- The multiplication of two odd sections cuts out the actual zero ideal of the branch section. -/
theorem doubleQuadricBranchAgreement [IsIntegral Q] (hb : b ≠ 0) :
    MMP.Mori.zeroSchemeIdeal (restrictedTwist j (-2)) 2 (doubleQuadricPairing j b) =
      doubleQuadricBranchIdeal j b := by
  let L := restrictedTwist j 4
  let e := doubleQuadricSquareDualIso j
  apply Scheme.IdealSheafData.ext
  funext U
  rw [MMP.Mori.zeroSchemeIdeal_ideal_eq_span_range]
  have range : (Set.range ((doubleQuadricPairing j b).val.app (op U.1)) : Set Γ(Q,U.1)) =
      Set.range ((dualEvalHom L b).val.app (op U.1)) := by
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.hom.val.app (op U.1) z, rfl⟩
    · rintro ⟨z,rfl⟩
      refine ⟨e.inv.val.app (op U.1) z, ?_⟩
      apply congrArg ((dualEvalHom L b).val.app (op U.1))
      exact (((_root_.SheafOfModules.evaluation Q.ringCatSheaf (op U.1)).mapIso e).toLinearEquiv.apply_symm_apply z)
  exact (congrArg (fun t : Set Γ(Q,U.1) => Ideal.span t) range).trans (doubleSolid_span_dualEval L b hb U)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

variable {k : Type u} [Field k] [CharZero k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
  (b : Γ(restrictedTwist j 4, ⊤)) (π : X ⟶ Q)

attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

set_option maxRecDepth 6000 in
/-- The regularity test on the charts with equation `z²=a` applies equally at branch points. -/
theorem doubleQuadric_nativeSmooth [IsIntegral Q] (q : Q ⟶ Spec (.of k)) [Smooth q]
    (hb : b ≠ 0) (branch : Smooth ((doubleQuadricBranchIdeal j b).subschemeι ≫ q)) :
    Smooth (doubleQuadricProjection j b ≫ q) := by
  let N := restrictedTwist j (-2)
  let σ := doubleQuadricPairing j b
  let f := doubleQuadricProjection j b
  let D := doubleQuadricBranchIdeal j b
  letI : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian q
  letI : Smooth (D.subschemeι ≫ q) := branch
  letI : IsFinite f := MMP.Mori.isFinite_cyclicCoverToBase N 2 σ (by decide)
  letI : IsAffineHom f := MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ
  have regQ := isRegular_of_smooth_over_field q
  have regD := isRegular_of_smooth_over_field (D.subschemeι ≫ q)
  have hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero (restrictedTwist j 4) b hb
  have eql := doubleQuadricBranchAgreement j b hb
  apply smooth_of_isRegular_over_perfectField
  intro x
  obtain ⟨U, hx, a, φ, onto, _, kernel, branchEq⟩ := MMP.Mori.exists_cyclicCover_chart N 2 σ (f x)
  refine ⟨⟨f ⁻¹ᵁ U.1, U.2.preimage f⟩, hx, ?_⟩
  have ideal : D.ideal U = Ideal.span {a} := (doubleSolid_affineIdealEq eql.symm U).trans branchEq
  letI : IsRegularRing Γ(Q,U.1) := ((isRegular_tfae_cover Q).out 1 2 rfl rfl).mp regQ U
  have regularElement := Stacks.Divisors.Eta.mem_nonZeroDivisors_of_ideal_eq_span D hD U ideal
  have regularQuotient : IsRegularRing (Γ(Q,U.1) ⧸ Ideal.span {a}) := by
    rw [← ideal]
    exact Abhyankar.isRegularRing_quotient_ideal D (((isRegular_tfae D.subscheme).out 1 2 rfl rfl).mp regD).2 U
  let ρ : k →+* Γ(Q,U.1) := (Q.presheaf.map (homOfLE le_top).op).hom.comp
    ((q.app ⊤).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have invertTwo : IsUnit (2 : Γ(Q,U.1)) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:k) ≠ 0)).map ρ
  letI : IsRegularRing (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a)) :=
    Stacks.CyclicCover.isRegularRing_adjoinRoot a (by decide : (2:ℕ) ≠ 0) invertTwo regularElement regularQuotient
  exact IsRegularRing.of_ringEquiv (R := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a))
    ((Ideal.quotEquivOfEq kernel.symm).trans (RingHom.quotientKerEquivOfSurjective onto) :
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C a) ≃+* Γ(DoubleQuadricCover j b, f ⁻¹ᵁ U.1))

/-- Only the even summand contributes constants, including for the original supplied model. -/
theorem doubleQuadric_connected [IsAlgClosed k] (q : Q ⟶ Spec (.of k))
    [IsProjectiveVariety k q] [Smooth q] [IsProper q] [IsIntegral Q]
    (d : topologicalKrullDim Q = 3) (ample : Scheme.Modules.IsAmple Q (restrictedTwist j 1))
    [IsAffineHom π] (alg : HasDoubleQuadricAlgebra j π b) : ConnectedSpace X := by
  let H := restrictedTwist j 1
  let N := restrictedTwist j (-2)
  let L := Stacks.Ample.tensorPowModule Q H 2
  letI : Stacks.Ample.IsInvertibleModule Q L := Stacks.Ample.isInvertibleModule_tensorPowModule Q H 2
  have hL : Stacks.Ample.IsAmple Q L := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 2
    (by decide) ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Q H).1 ample)
  let inv : N ≅ sheafDual L := restrictedTwistIsoPolarizationPower j H (Iso.refl H) (-2) ≪≫
    (recognitionInversePowerIsoDual H 2).some
  letI : Subsingleton (cohomologyOverField k q N 0) := recognitionNegativeCohomology q d L hL inv 0 (by decide)
  let O := doubleCoverStructure Q
  let U := doubleCoverStructure X
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 U :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ U).1
      (Stacks.SheafOfModules.isInvertible_unit X.presheaf X.ringCatIsSheaf)
  letI : U.IsQuasicoherent := isQuasicoherent_of_isInvertible U
  obtain ⟨sum⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k q O N 0
  let e := ((cohomologyOverFieldPushforwardIsoOfIsAffineHom k π q U 0 ≪≫
    cohomologyOverFieldIso k q (doubleQuadricPushforward j b π alg) 0).toLinearEquiv).trans sum
  letI : FiniteDimensional k (cohomologyOverField k q O 0) :=
    Module.finite_of_finrank_eq_succ (recognitionConstantRank q)
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ q).appTop) :=
    isIso_globalSections_of_finrank_cohomologyOverField_unit_zero_eq_one (π ≫ q) (by
      change Module.finrank k (cohomologyOverField k (π ≫ q) U 0) = 1
      rw [e.finrank_eq, Module.finrank_prod, Module.finrank_zero_of_subsingleton (M := cohomologyOverField k q N 0),
        add_zero]
      exact recognitionConstantRank q)
  exact connectedSpace_of_isIso_globalSections k (π ≫ q)

/-- Geometry and the genuine hyperplane cube of the supplied finite cover. -/
theorem doubleQuadric_geometry [IsAlgClosed k] [IsClosedImmersion j]
    (F : polyGrading k 4 2) (hF : F.val ≠ 0) (ideal : j.ker = PanelG.quadricThreefoldIdeal k F)
    (smoothQ : Smooth (j ≫ projToSpecCoeff k 4)) (hb : b ≠ 0)
    (smoothBranch : Smooth ((doubleQuadricBranchIdeal j b).subschemeι ≫ j ≫ projToSpecCoeff k 4))
    [IsFinite π] (alg : HasDoubleQuadricAlgebra j π b) :
    let q := j ≫ projToSpecCoeff k 4
    let s := π ≫ q
    let H := (Scheme.Modules.pullback π).obj (restrictedTwist j 1)
    IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
      ∃ (d : topologicalKrullDim X = 3) (_hp : IsProper s),
        Scheme.Modules.IsAmple X H ∧ selfIntersectionNumber k s (𝟙 X) 3 d.le H = 4 := by
  intro q s H
  obtain ⟨projQ, smQ, intQ, dQ, properQ, _, _, _, _, ample, _, cube, _⟩ :=
    PanelG.smoothQuadricThreefold_proved k Q j F hF ideal smoothQ
  letI : IsProjectiveVariety k q := projQ
  letI : IsProper q := properQ
  letI : Smooth q := smQ
  letI : IsIntegral Q := intQ
  let f := doubleQuadricProjection j b
  obtain ⟨e, triangle⟩ := doubleQuadricIso j b π alg
  letI : Surjective f := MMP.Mori.surjective_cyclicCoverToBase _ 2 _ (by decide)
  letI : Surjective π := by rw [← triangle]; infer_instance
  letI : Smooth (f ≫ q) := doubleQuadric_nativeSmooth j b q hb smoothBranch
  letI : Smooth s := by change Smooth (π ≫ q); rw [← triangle, Category.assoc]; infer_instance
  letI : ConnectedSpace X := doubleQuadric_connected j b π q dQ ample alg
  letI : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth s
  letI : IsVariety k s := {}
  have hπ := isProjectiveMorphism_of_isFinite π (restrictedTwist j 1)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Q _).1 ample)
  let projective : IsProjectiveVariety k s := (isProjectiveVariety_iff k _).2
    ⟨inferInstance, hπ.comp projQ.isProjective⟩
  letI : IsProper s := isProper_of_isProjectiveMorphism s projective.isProjective
  have d := (topologicalKrullDim_eq_of_isFinite_of_isDominant π).trans dQ
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := doubleQuadricRankTwo j b π alg
  have deg := Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank π 2
  refine ⟨projective, inferInstance, inferInstance, d, inferInstanceAs (IsProper s),
    isAmple_pullback_of_isFinite π (restrictedTwist j 1) ample, ?_⟩
  calc
    _ = (degreeOver π : ℤ) * selfIntersectionNumber k q (𝟙 Q) 3 dQ.le (restrictedTwist j 1) :=
      selfIntersectionNumber_pullback_of_isDominant k s q π rfl 3 d dQ _
    _ = 4 := by rw [← deg, cube]; decide

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectionFormula (tensorRightInvertible pushforwardTensorRightNatIso)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

@[instance_reducible] private noncomputable local instance quadricTwistTensor (S : Scheme.{u}) :
    MonoidalCategory S.Modules := Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.2

variable {k : Type u} [Field k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (π : X ⟶ Q)
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

noncomputable abbrev doubleQuadricTwist (n : ℤ) : X.Modules :=
  (Scheme.Modules.pullback π).obj (restrictedTwist j n)

theorem doubleQuadricPullInvertible (n : ℤ) : Stacks.Ample.IsInvertibleModule X (doubleQuadricTwist j π n) :=
  isInvertible_pullbackObj π (restrictedTwist j n)
attribute [local instance] doubleQuadricPullInvertible

noncomputable def doubleQuadricTwistZero : doubleQuadricTwist j π 0 ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullback π).mapIso (restrictedTwistZero j) ≪≫ pullbackObjUnitIsoUnit π

noncomputable def doubleQuadricTwistProduct (a b c : ℤ) (h : a + b = c) :
    doubleQuadricTwist j π a ⊗ doubleQuadricTwist j π b ≅ doubleQuadricTwist j π c :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso π _ _).symm ≪≫
    (Scheme.Modules.pullback π).mapIso (restrictedTwistProduct j a b c h)

noncomputable def doubleQuadricTwistPower (n : ℤ) :
    doubleQuadricTwist j π n ≅ Stacks.Ample.tensorPowModule X (doubleQuadricTwist j π 1) n :=
  (Scheme.Modules.pullback π).mapIso
      (restrictedTwistIsoPolarizationPower j _ (Iso.refl (restrictedTwist j 1)) n) ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso π (restrictedTwist j 1) n

set_option maxHeartbeats 450000 in
/-- The projection formula identifies the direct image of every integral twist on the supplied cover. -/
noncomputable def doubleQuadricTwistPushforward [IsAffineHom π]
    (b : Γ(restrictedTwist j 4, ⊤)) (alg : HasDoubleQuadricAlgebra j π b) (n : ℤ) :
    (Scheme.Modules.pushforward π).obj (doubleQuadricTwist j π n) ≅
      restrictedTwist j n ⊞ restrictedTwist j (n-2) := by
  let T := restrictedTwist j
  let L := T n
  let G := tensorRightInvertible Q L
  letI : Stacks.SheafOfModules.IsInvertible Q.presheaf Q.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 (doubleQuadricTwistInvertible j n)
  letI : G.IsEquivalence := Stacks.ProjectionFormula.isEquivalence_tensorRightInvertible Q L
  letI : G.Additive := Stacks.ProjectionFormula.additive_tensorRightInvertible Q L
  letI : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  let left (Z : Scheme.{u}) (M : Z.Modules) :
      (tensorRightInvertible Z M).obj (doubleCoverStructure Z) ≅ M :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor Z.presheaf Z.ringCatSheaf.2 M
  exact (Scheme.Modules.pushforward π).mapIso (left X (doubleQuadricTwist j π n)).symm ≪≫
    (pushforwardTensorRightNatIso π L).app (doubleCoverStructure X) ≪≫
    G.mapIso (doubleQuadricPushforward j b π alg) ≪≫ G.mapBiprod (doubleCoverStructure Q) (T (-2)) ≪≫
    biprod.mapIso (left Q L) (restrictedTwistProduct j (-2) n (n-2) (by omega))

/-- Affine pushforward computes the actual finite-dimensional vector spaces in any degree. -/
theorem doubleQuadricCohomology [IsAffineHom π] (b : Γ(restrictedTwist j 4, ⊤))
    (alg : HasDoubleQuadricAlgebra j π b) (q : Q ⟶ Spec (.of k)) (n : ℤ) (i : ℕ) :
    Nonempty (cohomologyOverField k (π ≫ q) (doubleQuadricTwist j π n) i ≃ₗ[k]
      cohomologyOverField k q (restrictedTwist j n) i × cohomologyOverField k q (restrictedTwist j (n-2)) i) := by
  let L := doubleQuadricTwist j π n
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 (doubleQuadricPullInvertible j π n)
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  obtain ⟨e⟩ := nonempty_cohomologyOverField_biprod_linearEquiv k q (restrictedTwist j n)
    (restrictedTwist j (n-2)) i
  exact ⟨((cohomologyOverFieldPushforwardIsoOfIsAffineHom k π q L i ≪≫
    cohomologyOverFieldIso k q (doubleQuadricTwistPushforward j π b alg n) i).toLinearEquiv).trans e⟩

/-- The Serre reflection is `a ↦ -3-a` on the quadric base and `a ↦ -1-a` on its double cover. -/
theorem doubleQuadricTopReflection [IsAffineHom π] (b : Γ(restrictedTwist j 4, ⊤))
    (alg : HasDoubleQuadricAlgebra j π b) (q : Q ⟶ Spec (.of k)) [IsProjectiveVariety k q]
    [IsProper q] [Smooth q] (d : topologicalKrullDim Q = 3) (w : canonicalBundle q ≅ restrictedTwist j (-3))
    (n : ℤ) :
    Module.finrank k (cohomologyOverField k (π ≫ q) (doubleQuadricTwist j π (-(n+1))) 3) =
      Module.finrank k (cohomologyOverField k (π ≫ q) (doubleQuadricTwist j π n) 0) := by
  let T := restrictedTwist j
  letI (a : ℤ) : (T a).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k q _
  letI (a : ℤ) (i : ℕ) := finiteDimensional_cohomologyOverField_of_isProper k q (T a) i
  have reflBase (a : ℤ) : Module.finrank k (cohomologyOverField k q (T a) 3) =
      Module.finrank k (cohomologyOverField k q (T (-3-a)) 0) := by
    let inv : T a ≅ sheafDual (T (-a)) :=
      Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf Q.presheaf Q.ringCatSheaf.2
        (T (-a)) (T a) (restrictedTwistProduct j (-a) a 0 (by omega) ≪≫ restrictedTwistZero j)
    exact recognitionSerreTopRank q d (T (-a)) inv
      (whiskerRightIso w (T (-a)) ≪≫ restrictedTwistProduct j (-3) (-a) (-3-a) (by omega))
  obtain ⟨e₃⟩ := doubleQuadricCohomology j π b alg q (-(n+1)) 3
  obtain ⟨e₀⟩ := doubleQuadricCohomology j π b alg q n 0
  rw [e₃.finrank_eq, e₀.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    reflBase (-(n+1)), reflBase (-(n+1)-2)]
  rw [show -3 - -(n+1) = n-2 by omega, show -3 - (-(n+1)-2) = n by omega, add_comm]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Ample (tensorPowModule)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

@[instance_reducible] private noncomputable local instance canonicalTensor (S : Scheme.{u}) :
    MonoidalCategory S.Modules := Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.2

attribute [local instance] recognitionDivisorInvertible doubleQuadricPullInvertible
  doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

/-- A monomorphism of two line bundles which preserves the dimension of sections in every
nonnegative ample twist is an isomorphism. Only one generated twist is used. -/
theorem iso_lineMap_of_twist_ranks {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s]
    (H M N : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X N]
    (ample : Scheme.Modules.IsAmple X H) (φ : M ⟶ N) [Mono φ]
    (ranks : ∀ n : ℕ, let E := tensorPowModule X H (n : ℤ)
      Module.finrank k (globalSectionsOverField k s (M ⊗ E)) =
      Module.finrank k (globalSectionsOverField k s (N ⊗ E))) : IsIso φ := by
  classical
  letI : N.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s N
  obtain ⟨a, high⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple H
    (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X H ample) N (isQuasicoherent_of_isCoherent N)
    (_root_.SheafOfModules.IsCoherent.isFiniteType (M := N))
  let n := a.toNat
  let E := tensorPowModule X H (n : ℤ)
  letI : Stacks.Ample.IsInvertibleModule X E := Stacks.Ample.isInvertibleModule_tensorPowModule X H _
  let T : X.Modules ⥤ X.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj E
  letI : T.IsEquivalence := Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X E
  letI : T.ReflectsIsomorphisms := reflectsIsomorphisms_of_full_and_faithful T
  letI : T.PreservesMonomorphisms := inferInstance
  let coh (V : X.Modules) [Stacks.Ample.IsInvertibleModule X V] : (V ⊗ E).IsCoherent := by
    letI : Stacks.Ample.IsInvertibleModule X (V ⊗ E) := (Stacks.SheafOfModules.isInvertible_schemeTensor X V E
      (Stacks.RelativeVeryAmple.stacksIsInvertible X V) (Stacks.RelativeVeryAmple.stacksIsInvertible X E)).toAlgebraicGeometry
    exact AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
  letI : FiniteDimensional k (globalSectionsOverField k s (M ⊗ E)) := @recognitionSectionsFinite k _ X s _ _ (coh M)
  letI : FiniteDimensional k (globalSectionsOverField k s (N ⊗ E)) := @recognitionSectionsFinite k _ X s _ _ (coh N)
  let S : X.Modules ⥤ ModuleCat.{u} k := _root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)) ⋙
    ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom
  let ψ : M ⊗ E ⟶ N ⊗ E := T.map φ
  letI : Mono ψ := Functor.map_mono T φ
  let l : globalSectionsOverField k s (M ⊗ E) →ₗ[k] globalSectionsOverField k s (N ⊗ E) := (S.map ψ).hom
  have inj : Function.Injective l := Stacks.AlgebraicGeometry.Modules.injective_app_of_mono ψ ⊤
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := l) (ranks n)).1 inj
  obtain ⟨σ,_⟩ := high (n : ℤ) (by dsimp [n]; omega)
  let gen : (N ⊗ E).GeneratingSections := _root_.SheafOfModules.GeneratingSections.equivOfIso
    (Stacks.AmplePullbackPart1.tensorIsoTensorModules X N E) σ
  letI : Epi ψ := epi_of_isGeneratedByGlobalSections_of_surjective ψ ⟨gen⟩
    (surjective_sectionsMap_of_surjective_app_top ψ sur)
  letI : IsIso (T.map φ) := isIso_of_mono_of_epi ψ
  exact isIso_of_reflects_iso φ T

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (b : Γ(restrictedTwist j 4, ⊤)) (π : X ⟶ Q)

/-- The reflection in the cohomology of the actual double cover identifies the intrinsic
third forms with its inverse hyperplane line. -/
theorem doubleQuadric_canonical [IsFinite π] (alg : HasDoubleQuadricAlgebra j π b)
    (q : Q ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q] [IsProper q]
    (dQ : topologicalKrullDim Q = 3) (wQ : canonicalBundle q ≅ restrictedTwist j (-3))
    [proj : IsProjectiveVariety k (π ≫ q)] [Smooth (π ≫ q)] [IsProper (π ≫ q)] [IsIntegral X]
    (d : topologicalKrullDim X = 3) (ample : Scheme.Modules.IsAmple X (doubleQuadricTwist j π 1)) :
    Nonempty (canonicalBundle (π ≫ q) ≅ doubleQuadricTwist j π (-1)) := by
  classical
  let s := π ≫ q
  let T := doubleQuadricTwist j π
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
    doubleQuadricTwistProduct j π a (-a) 0 (by omega) ≪≫ doubleQuadricTwistZero j π
  let dual (a : ℤ) : T (-a) ≅ sheafDual (T a) :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 (T a) (T (-a)) (cancel a)
  have reflectH := doubleQuadricTopReflection j π b alg q dQ wQ
  have one : Module.finrank k (globalSectionsOverField k s A) = 1 := by
    rw [finrank_globalSectionsOverField]
    exact (recognitionSerreTopRank s d H (dual 1) (Iso.refl A)).symm.trans
      ((reflectH 0).trans ((finrank_cohomologyOverField_eq_of_iso k s (doubleQuadricTwistZero j π) 0).trans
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
    let p : E ≅ T n := (doubleQuadricTwistPower j π (n : ℤ)).symm
    let vTwist : w ⊗ T a ≅ A ⊗ E := whiskerLeftIso w (doubleQuadricTwistProduct j π 1 n a (by dsimp [a]; omega)).symm ≪≫
      (α_ w H (T n)).symm ≪≫ whiskerLeftIso A p.symm
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
    exact (finrank_cohomologyOverField_eq_of_iso k s ((λ_ E) ≪≫ p) 0).trans
      ((reflectH n).symm.trans (recognitionSerreTopRank s d (T a) (dual a) vTwist)))
  exact ⟨(ρ_ w).symm ≪≫ whiskerLeftIso w (cancel 1).symm ≪≫ (α_ w H (T (-1))).symm ≪≫
    whiskerRightIso (asIso φ).symm (T (-1)) ≪≫ λ_ (T (-1))⟩

/-- The inverse of the canonical line on the supplied cover is its actual pullback hyperplane. -/
noncomputable def doubleQuadricAnticanonical (q : Q ⟶ Spec (.of k)) (can : canonicalBundle (π ≫ q) ≅ doubleQuadricTwist j π (-1)) :
    sheafDual (canonicalBundle (π ≫ q)) ≅ doubleQuadricTwist j π 1 :=
  (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2 _ _
    (whiskerRightIso can (doubleQuadricTwist j π 1) ≪≫
      doubleQuadricTwistProduct j π (-1) 1 0 (by decide) ≪≫ doubleQuadricTwistZero j π)).symm

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelB.DegreeBound
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

/-- A degree-four line admits no integral Picard root of exponent bigger than one. -/
theorem greatest_root_one_of_cube_four {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X ≤ 3)
    (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dim A = 4) :
    IsGreatest {n : ℤ | 0 < n ∧ ∃ L : X.picardGroup, X.picardClass A
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv) = n • L} 1 := by
  refine ⟨⟨by decide, _, (one_zsmul _).symm⟩, ?_⟩
  rintro n ⟨npos,c,root⟩
  obtain ⟨L,i,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  letI : Stacks.Ample.IsInvertibleModule X L := i.toAlgebraicGeometry
  have divides : n^3 ∣ (4:ℤ) := ⟨selfIntersectionNumber k s (𝟙 X) 3 dim L,
    vol.symm.trans (cube_of_picardClass_eq_zsmul s dim A L n root)⟩
  have le := Int.le_of_dvd (by decide : 0 < (4:ℤ)) divides
  by_contra! bad
  have h : (2:ℤ) ≤ n := by omega
  exact (by decide : ¬ (2:ℤ)^3 ≤ 4) ((pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) h 3).trans le)

/-- Saturation of a rank-one subgroup from the genuine trilinear cubic pairing and the
zero numerical kernel on a smooth Fano threefold. -/
theorem picard_of_twice_in_hyperplane {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] [IsProper s] [IsIntegral X]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [h : Stacks.Ample.IsInvertibleModule X H]
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H) (fano : Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)))
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 4)
    (twice : ∀ c : X.picardGroup, ∃ n : ℤ, (2:ℤ) • c = n • X.picardClass H h) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧ MMP.Mori.picardNumber s = 1 := by
  let h0 := X.picardClass H h
  let P := picardIntersection k s (𝟙 X) 3 dim.le
  have scl (n : ℤ) (c : X.picardGroup) :
      P (fun _ => n • c) = n ^ 3 * P (fun _ => c) := by
    simpa using P.map_smul_univ (fun _ => n) (fun _ => c)
  have h0cube : P (fun _ => h0) = 4 := (picardIntersection_picardClass k s (𝟙 X) 3 dim.le (fun _ => H)).trans vol
  have sur : Function.Surjective (zmultiplesHom X.picardGroup h0) := by
    intro c
    obtain ⟨n,hn⟩ := twice c
    have eq : (2:ℤ)^3 * P (fun _ => c) = n^3 * 4 := (scl 2 c).symm.trans
      ((congrArg (fun a : X.picardGroup => P (fun _ => a)) hn).trans ((scl n h0).trans (by rw [h0cube])))
    have evenCube : (2:ℤ) ∣ n^3 := ⟨P (fun _ => c), by nlinarith [eq]⟩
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
  let ℓ := P.toLinearMap (fun _ => h0) 0
  have value : ℓ h0 = 4 := by
    simpa [ℓ, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using h0cube
  have inj : Function.Injective (zmultiplesHom X.picardGroup h0) := by
    intro a b eq
    change a • h0 = b • h0 at eq
    have eq' : a * 4 = b * 4 := by simpa [map_zsmul, value, zsmul_eq_mul] using congrArg ℓ eq
    omega
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s dim
  exact ⟨⟨inj, sur⟩, picardNumber_one_of_ample_picardGenerator s H C ample sur⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricPullInvertible

/-- All the supplied-cover invariants through the volume and exact Fano index.
This proof of the index uses the integral cube alone after identifying the actual anticanonical line. -/
theorem doubleQuadricPolarizationIndex {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Q X : Scheme.{u}} (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 2) (hF : F.val ≠ 0) (ideal : j.ker = PanelG.quadricThreefoldIdeal k F)
    (smoothQ : Smooth (j ≫ projToSpecCoeff k 4)) (b : Γ(restrictedTwist j 4,⊤)) (hb : b ≠ 0)
    (smoothBranch : Smooth ((doubleQuadricBranchIdeal j b).subschemeι ≫ j ≫ projToSpecCoeff k 4))
    (π : X ⟶ Q) [IsFinite π] (alg : HasDoubleQuadricAlgebra j π b) :
    let s := π ≫ j ≫ projToSpecCoeff k 4
    let H := doubleQuadricTwist j π 1
    let w := canonicalBundle s
    let A := sheafDual w
    IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
      ∃ (d : topologicalKrullDim X = 3) (_ : IsProper s) (_ : Stacks.Ample.IsInvertibleModule X H)
        (_ : Stacks.Ample.IsInvertibleModule X w) (a : Stacks.Ample.IsInvertibleModule X A),
        Nonempty (w ≅ doubleQuadricTwist j π (-1)) ∧ Nonempty (A ≅ H) ∧
        Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
        selfIntersectionNumber k s (𝟙 X) 3 d.le H = 4 ∧ selfIntersectionNumber k s (𝟙 X) 3 d.le A = 4 ∧
        IsGreatest {m : ℤ | 0 < m ∧ ∃ c : X.picardGroup, X.picardClass A
          ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 a) = m • c} 1 := by
  intro s H w A
  let q := j ≫ projToSpecCoeff k 4
  obtain ⟨pQ,sQ,iQ,dQ,properQ,_,_,_,⟨cw⟩,_⟩ := PanelG.smoothQuadricThreefold_proved k Q j F hF ideal smoothQ
  letI : IsProjectiveVariety k q := pQ
  letI : IsProper q := properQ
  letI : Smooth q := sQ
  letI : IsIntegral Q := iQ
  obtain ⟨pX,sX,iX,dX,properX,amp,cube⟩ := doubleQuadric_geometry j b π F hF ideal smoothQ hb smoothBranch alg
  letI : IsProjectiveVariety k s := pX
  letI : IsProper s := properX
  letI : Smooth s := sX
  letI : IsIntegral X := iX
  letI : MMP.Mori.IsVariety k s := pX.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dX
  letI hw : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI ha : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dX
  obtain ⟨wx⟩ := doubleQuadric_canonical j b π alg q dQ cw dX amp
  let ah : A ≅ H := doubleQuadricAnticanonical j π q wx
  have ampA : Scheme.Modules.IsAmple X A := Scheme.Modules.isAmple_of_iso ah.symm amp
  have vol : selfIntersectionNumber k s (𝟙 X) 3 dX.le A = 4 :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dX.le (fun _ => A) (fun _ => H) (fun _ => ⟨ah⟩)).trans cube
  exact ⟨pX,sX,iX,dX,properX,doubleQuadricPullInvertible j π 1,hw,ha,⟨wx⟩,⟨ah⟩,
    amp,ampA,cube,vol,greatest_root_one_of_cube_four s dX.le A vol⟩

end FanoThreefolds.PanelE

end
