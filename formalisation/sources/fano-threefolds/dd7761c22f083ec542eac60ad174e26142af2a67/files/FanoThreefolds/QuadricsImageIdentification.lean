import FanoThreefolds.QuadricsConstructionSecondCut
import FanoThreefolds.QuadricsEquations
import FanoThreefolds.QuadricsImageCutEuler
import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension
import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafKer
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceTwistCohomology
import FanoThreefolds.QuadricsRelations

section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection
  isCoherent_twistingSheaf_polyGrading twistTensorIsoTwist)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance quadricEulerMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k]

private theorem quadricTwistCoherent {X : Scheme.{u}} (j : X ⟶ Proj (polyGrading k 5))
    [IsClosedImmersion j] (n : ℤ) : (quadricsTwist j n).IsCoherent := by
  letI : IsLocallyNoetherian (Proj (polyGrading k 5)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
  letI : IsLocallyNoetherian X := isLocallyNoetherian_of_isClosedImmersion j
  exact @isCoherent_pullback _ _ inferInstance j _ (isCoherent_twistingSheaf_polyGrading k 5 n)

/-- Transport of the Euler characteristic along equality of structure maps. -/
theorem quadrics_euler_congr_map {Y : Scheme.{u}} {p q : Y ⟶ Spec (.of k)}
    [IsProper p] [IsProper q] (h : p = q) (B : Y.Modules) [B.IsCoherent] :
    eulerCharacteristic k p B = eulerCharacteristic k q B := by
  subst q
  rfl

/-- Euler characteristic of the actual restricted ambient twist. -/
noncomputable abbrev quadricImageEuler {X : Scheme.{u}} (j : X ⟶ Proj (polyGrading k 5))
    [IsClosedImmersion j] (n : ℤ) : ℤ :=
  @eulerCharacteristic k _ X (j ≫ projToSpecCoeff k 5) inferInstance
    (quadricsTwist j n) (quadricTwistCoherent j n)

noncomputable abbrev fiveSpaceTwistEuler (k : Type u) [Field k] (n : ℤ) : ℤ :=
  @eulerCharacteristic k _ _ (projToSpecCoeff k 5) inferInstance
    (twistingSheaf (polyGrading k 5) n) (isCoherent_twistingSheaf_polyGrading k 5 n)

private theorem firstQuadricEuler (F : polyGrading k 5 2) (hF : F.val ≠ 0) (n : ℤ) :
    quadricImageEuler (quadricIdeal k F).subschemeι n =
      fiveSpaceTwistEuler k n - fiveSpaceTwistEuler k (n - 2) := by
  let A := polyGrading k 5
  let P := AlgebraicGeometry.Proj A
  let p := projToSpecCoeff k 5
  let T : ℤ → (AlgebraicGeometry.Proj A).Modules := twistingSheaf A
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule P (T a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) a
  letI (a : ℤ) : (T a).IsCoherent := isCoherent_twistingSheaf_polyGrading k 5 a
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 5
  letI : (quadricsTwist (quadricIdeal k F).subschemeι n).IsCoherent :=
    quadricTwistCoherent _ n
  let z : Γ(T 2, ⊤) := degreeSection A 2 F
  let t := Stacks.SheafOfModules.sectionsOfTop (T 2) z
  have ev : t.eval (op ⊤) = z := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := P) (T 2) t
    (ev.trans_ne (degreeSection_ne_zero k 5 2 F hF))
  exact quadrics_regularCut_euler p (T 2) t reg (quadricIdeal k F) (congrArg (zeroScheme P (T 2)) ev)
    (T (n-2)) (T n) (twistTensorIsoTwist A
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 6) k) (n-2) 2 n (by omega))

/-- The Koszul Euler formula for the actual successive cuts in two quadrics,
valid at every integer twist whether the intersection is smooth or not. -/
theorem quadrics_iterated_twistEuler (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) (n : ℤ) :
    let Q := quadricIdeal k F
    let D := (quadricIdeal k G).comap Q.subschemeι
    quadricImageEuler (D.subschemeι ≫ Q.subschemeι) n =
      fiveSpaceTwistEuler k n - 2 * fiveSpaceTwistEuler k (n-2) + fiveSpaceTwistEuler k (n-4) := by
  intro Q D
  let A := polyGrading k 5
  let T : ℤ → (AlgebraicGeometry.Proj A).Modules := twistingSheaf A
  let p := projToSpecCoeff k 5
  let i := Q.subschemeι
  let j := D.subschemeι
  let V := quadricsTwist i
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule (Proj A) (T a) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) a
  letI (a : ℤ) : Stacks.Ample.IsInvertibleModule Q.subscheme (V a) := isInvertible_pullbackObj i (T a)
  letI (a : ℤ) : (V a).IsCoherent := quadricTwistCoherent i a
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj A) := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian Q.subscheme := isLocallyNoetherian_of_isClosedImmersion i
  letI : IsLocallyNoetherian D.subscheme := isLocallyNoetherian_of_isClosedImmersion j
  letI : ((Scheme.Modules.pullback j).obj (V n)).IsCoherent := isCoherent_pullback j _
  letI : (quadricsTwist (j ≫ i) n).IsCoherent := quadricTwistCoherent _ _
  let t := quadricsSecondSection F G
  let z : Γ(T 2, ⊤) := degreeSection A 2 G
  have eqD : zeroScheme Q.subscheme (V 2) (t.eval (op ⊤)) = D :=
    (congrArg (zeroScheme Q.subscheme (V 2)) (Stacks.SheafOfModules.sectionsOfTop_eval_top _ _)).trans
      (Stacks.Divisors.zeroScheme_pullback i (T 2) z)
  let product : V (n-2) ⊗ V 2 ≅ V n :=
    (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso i (T (n-2)) (T 2)).symm ≪≫
      (Scheme.Modules.pullback i).mapIso (twistTensorIsoTwist A
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 6) k) (n-2) 2 n (by omega))
  have cut := quadrics_regularCut_euler (i ≫ p) (V 2) t (quadrics_second_regular F G reg)
    D eqD (V (n-2)) (V n) product
  let ecomp : (Scheme.Modules.pullback j).obj (V n) ≅ quadricsTwist (j ≫ i) n :=
    (Scheme.Modules.pullbackComp j i).app (T n)
  have comp := eulerCharacteristic_eq_of_iso k (j ≫ i ≫ p) ecomp
  have second : quadricImageEuler (j ≫ i) n = quadricImageEuler i n - quadricImageEuler i (n-2) := by
    exact (quadrics_euler_congr_map (Category.assoc j i p) (quadricsTwist (j ≫ i) n)).trans
      (comp.symm.trans cut)
  rw [second, firstQuadricEuler F (quadrics_pair_cancel F G reg).1 n,
    firstQuadricEuler F (quadrics_pair_cancel F G reg).1 (n-2), show n-2-2=n-4 by ring]
  ring

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf isCoherent_twistingSheaf_polyGrading)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

/-- The twists of five-space used by both the hyperplane cube and the eventual
Hilbert function, including the acyclic range down to degree minus five. -/
theorem fiveSpaceTwistEuler_eq (k : Type u) [Field k] (a : ℤ) (ha : -5 ≤ a) :
    fiveSpaceTwistEuler k a =
      if 0 ≤ a then (((a.toNat + 5).choose 5 : ℕ) : ℤ) else 0 := by
  let p := projToSpecCoeff k 5
  let T : (AlgebraicGeometry.Proj (polyGrading k 5)).Modules := twistingSheaf (polyGrading k 5) a
  letI : T.IsCoherent := isCoherent_twistingSheaf_polyGrading k 5 a
  have cmp (q : ℕ) : Module.finrank k (cohomologyOverField k p T q) =
      Module.finrank k (twistCohomology k 5 a q) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 5 T q).toLinearEquiv.finrank_eq
  have vanish (q : ℕ) (hq : q ≠ 0) : Module.finrank k (twistCohomology k 5 a q) = 0 := by
    have hz : Limits.IsZero (twistCohomology k 5 a q) := by
      by_cases top : q = 5
      · subst q
        exact isZero_twistCohomology_top_of_lt k 4 (by omega)
      · exact isZero_twistCohomology k 5 a q (by omega)
    letI := ModuleCat.subsingleton_of_isZero hz
    exact Module.finrank_zero_of_subsingleton
  change eulerCharacteristic k p T = _
  rw [eulerCharacteristic_eq_finsum]
  simp only [cmp]
  rw [finsum_eq_single _ 0 (fun q hq => by simp [vanish q hq]), pow_zero, one_mul]
  split_ifs with h
  · rw [(twistCohomologyIsoHomogeneous k 5 a h).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin,
      show 5 + 1 + a.toNat - 1 = a.toNat + 5 by omega, Nat.choose_symm_add]
  · letI := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology k 5 a 0 (by omega))
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

private theorem binomial_five (m : ℕ) :
    120 * (((m+5).choose 5 : ℕ) : ℤ) =
      ((m:ℤ)+1)*((m:ℤ)+2)*((m:ℤ)+3)*((m:ℤ)+4)*((m:ℤ)+5) := by
  have h := congrArg (fun a : ℕ => (a : ℤ)) (Nat.ascFactorial_eq_factorial_mul_choose m 5)
  norm_num [Nat.ascFactorial, Nat.factorial] at h
  linear_combination -h

/-- The eventual Hilbert polynomial of the actual intersection, with a natural
argument shifted by four so all three ambient binomial coefficients exist. -/
theorem quadrics_iterated_hilbert {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (reg : IsRegularQuadricPair F G) (m : ℕ) :
    let Q := quadricIdeal k F
    let D := (quadricIdeal k G).comap Q.subschemeι
    let n : ℤ := (m : ℤ) + 4
    6 * quadricImageEuler (D.subschemeι ≫ Q.subschemeι) n =
      4*n*(n+1)*(n+2) + 6*(n+1) := by
  dsimp only
  rw [quadrics_iterated_twistEuler F G reg]
  simp (disch := omega) only [fiveSpaceTwistEuler_eq, if_pos]
  rw [show ((m : ℤ) + 4).toNat = m+4 by omega,
    show ((m : ℤ) + 4 - 2).toNat = m+2 by omega,
    show ((m : ℤ) + 4 - 4).toNat = m by omega]
  have h4 := binomial_five (m+4)
  have h2 := binomial_five (m+2)
  have h0 := binomial_five m
  push_cast at h4 h2
  apply (mul_right_inj' (by decide : (20 : ℤ) ≠ 0)).mp
  linear_combination h4 - 2 * h2 + h0

end FanoThreefolds

end

section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule)

universe u

namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance imageDetectionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] {W X : Scheme.{u}}

private theorem imageIdeal_zero_of_twistedEuler (p : W ⟶ Spec (.of k)) [IsProper p]
    (L : W.Modules) [Stacks.Ample.IsInvertibleModule W L] (ample : Scheme.Modules.IsAmple W L)
    (I : W.Modules) [hI : I.IsCoherent]
    (hz : ∀ n : ℕ, 4 ≤ n →
      let E := tensorPowModule W L (n : ℤ)
      letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
      letI : (I ⊗ E : W.Modules).IsCoherent :=
        AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent W.toRingedSpace I E
      eulerCharacteristic k p (I ⊗ E) = 0) :
    IsZero I := by
  have hL := Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple W L ample
  obtain ⟨a,ha⟩ :=
    Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L hL I
      (isQuasicoherent_of_isCoherent I) (_root_.SheafOfModules.IsCoherent.isFiniteType (M := I))
  obtain ⟨b,hb⟩ := Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist p I L hL
  let n := max 4 (max a.toNat b)
  have na : a ≤ (n : ℤ) := by dsimp [n]; omega
  have nb : b ≤ n := by dsimp [n]; omega
  have nn : 4 ≤ n := le_max_left _ _
  let E := tensorPowModule W L (n : ℤ)
  let T := (Stacks.SheafOfModules.Tensor.sheafTensor W.sheaf).flip.obj E
  letI : T.IsEquivalence := Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule W E
  let A := T.obj I
  letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
  letI : A.IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent W.toRingedSpace I E
  have van (i : ℕ) (hi : 0 < i) : IsZero (cohomologyOverField k p A i) :=
    (isZero_cohomologyOverField_iff_isZero_hgroup k p A i).2 (hb n i nb hi)
  have χ : eulerCharacteristic k p A =
      (Module.finrank k (cohomologyOverField k p A 0) : ℤ) :=
    finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero k p A van
  have ez : eulerCharacteristic k p A = 0 := hz n nn
  have hzero : Module.finrank k (globalSectionsOverField k p A) = 0 := by
    rw [finrank_globalSectionsOverField]
    omega
  letI := recognitionSectionsFinite p A
  letI : Subsingleton (globalSectionsOverField k p A) := Module.finrank_zero_iff.mp hzero
  have top_eq (a b : Γ(A, ⊤)) : a = b :=
    @Subsingleton.elim (globalSectionsOverField k p A) inferInstance a b
  letI : Subsingleton A.sections :=
    ⟨fun a b => (Stacks.NonvanishingSpelling.sectionsEquiv W A).injective (top_eq _ _)⟩
  obtain ⟨σ, _⟩ := ha _ na
  let gen : A.GeneratingSections := _root_.SheafOfModules.GeneratingSections.equivOfIso
    (Stacks.AmplePullbackPart1.tensorIsoTensorModules W I E) σ
  have zero : IsZero A := by
    apply IsZero.of_epi_eq_zero gen.π
    apply A.freeHomEquiv.injective
    funext i
    exact Subsingleton.elim _ _
  apply (IsZero.iff_id_eq_zero I).mpr
  apply T.map_injective
  rw [T.map_id, T.map_zero]
  exact zero.eq_of_src _ _

/-- Equality in every sufficiently high Hilbert degree of an ambient proper scheme and a
closed subscheme forces the closed immersion to be an isomorphism.  The possible scheme
structure in their difference is detected by its coherent ideal. -/
theorem quadrics_closedImmersion_isIso_of_twistEuler (p : W ⟶ Spec (.of k)) [IsProper p]
    (i : X ⟶ W) [IsClosedImmersion i]
    (L : W.Modules) [Stacks.Ample.IsInvertibleModule W L] (ample : Scheme.Modules.IsAmple W L)
    (eqn : ∀ n : ℕ, 4 ≤ n →
      let E := tensorPowModule W L (n : ℤ)
      letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
      letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback i).obj E) :=
        isInvertible_pullbackObj i E
      letI : ((Scheme.Modules.pullback i).obj E).IsCoherent :=
        AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) _
      eulerCharacteristic k p E = eulerCharacteristic k (i ≫ p) ((Scheme.Modules.pullback i).obj E)) :
    IsIso i := by
  letI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian X := isLocallyNoetherian_of_isClosedImmersion i
  let I := Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom
  let O := _root_.SheafOfModules.unit W.ringCatSheaf
  let OX := _root_.SheafOfModules.unit X.ringCatSheaf
  let A := (Scheme.Modules.pushforward i).obj OX
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k p
  letI : OX.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ p)
  letI : A.IsCoherent := Stacks.Chow.isCoherent_pushforwardStructureSheaf i
  letI : I.IsCoherent := Stacks.AlgebraicGeometry.ProperMapping.isCoherent_kernel_modules
    (inferInstanceAs O.IsCoherent) (inferInstanceAs A.IsCoherent)
    (_root_.SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom)
  have zero : IsZero I := by
    apply imageIdeal_zero_of_twistedEuler p L ample I
    intro n hn
    let E := tensorPowModule W L (n : ℤ)
    letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
    letI : ((Scheme.Modules.pullback i).obj E).IsCoherent := isCoherent_pullback i E
    let T := (Stacks.SheafOfModules.Tensor.sheafTensor W.sheaf).flip.obj E
    letI : T.IsEquivalence := Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule W E
    letI : (T.obj I).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent W.toRingedSpace I E
    letI : (T.obj O).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent W.toRingedSpace O E
    letI : (T.obj A).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent W.toRingedSpace A E
    have ses := (Stacks.Cohomology.AmpleH1.shortExact_idealSheaf i).map_of_exact T
    have he := @eulerCharacteristic_add_of_shortExact k _ W p _ _ ses
      (inferInstanceAs (T.obj I).IsCoherent) (inferInstanceAs (T.obj O).IsCoherent)
      (inferInstanceAs (T.obj A).IsCoherent)
    change eulerCharacteristic k p (T.obj O) =
      eulerCharacteristic k p (T.obj I) + eulerCharacteristic k p (T.obj A) at he
    have l : eulerCharacteristic k p (T.obj O) = eulerCharacteristic k p E :=
      eulerCharacteristic_unit_tensorSheaf k p E inferInstance inferInstance
    have r : eulerCharacteristic k p (T.obj A) =
        eulerCharacteristic k (i ≫ p) ((Scheme.Modules.pullback i).obj E) :=
      eulerCharacteristic_tensorSheaf_pushforward_unit_of_isClosedImmersion k i p E
        inferInstance inferInstance inferInstance inferInstance
    have eq : eulerCharacteristic k p E =
        eulerCharacteristic k (i ≫ p) ((Scheme.Modules.pullback i).obj E) := eqn n hn
    change eulerCharacteristic k p (T.obj I) = 0
    omega
  apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
  apply le_antisymm _ bot_le
  intro U x hx
  obtain ⟨y,hy⟩ := (Stacks.ClosedImmersion.mem_ker_ideal_iff_exists_idealSheaf_section i U x).mp hx
  have hι : Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom = 0 := zero.eq_of_src _ _
  rw [hι] at hy
  change x = 0
  exact hy.symm

end FanoThreefolds

end

section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf isCoherent_twistingSheaf_polyGrading)
open Stacks.Ample (tensorPowModule)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance imageIdentificationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A closed subscheme of the regular intersection having its Hilbert polynomial
has precisely the sum of the two quadratic zero-scheme ideals as its kernel. -/
theorem quadrics_ideal_eq_of_hilbert (j : X ⟶ Proj (polyGrading k 5)) [IsClosedImmersion j]
    (F G : polyGrading k 5 2) (reg : IsRegularQuadricPair F G)
    (contains : quadricIdeal k F ⊔ quadricIdeal k G ≤ j.ker)
    (hilbert : ∀ n : ℕ, 4 ≤ n →
      6 * quadricImageEuler j (n : ℤ) = 4*(n:ℤ)*(n+1)*(n+2) + 6*(n+1)) :
    j.ker = quadricIdeal k F ⊔ quadricIdeal k G := by
  let A := polyGrading k 5
  let P := AlgebraicGeometry.Proj A
  let T : ℤ → P.Modules := twistingSheaf A
  let Q := quadricIdeal k F
  let D := (quadricIdeal k G).comap Q.subschemeι
  let W := D.subscheme
  let i := D.subschemeι ≫ Q.subschemeι
  let p := i ≫ projToSpecCoeff k 5
  have eqI : i.ker = quadricIdeal k F ⊔ quadricIdeal k G := quadrics_composite_kernel F G
  let g := IsClosedImmersion.lift i j (eqI.le.trans contains)
  have fac : g ≫ i = j := IsClosedImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (g ≫ i) := fac.symm ▸ (inferInstance : IsClosedImmersion j)
  letI : IsClosedImmersion g := IsClosedImmersion.of_comp_isClosedImmersion g i
  let L := quadricsTwist i 1
  letI (n : ℤ) : Stacks.Ample.IsInvertibleModule P (T n) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 5) n
  letI : Stacks.Ample.IsInvertibleModule W L := isInvertible_pullbackObj i (T 1)
  have ample : Scheme.Modules.IsAmple W L :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i (T 1)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple P (T 1)).2
        (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 5))
  have ww (n : ℕ) (hn : 4 ≤ n) : quadricImageEuler i (n : ℤ) = quadricImageEuler j (n : ℤ) := by
    have w := quadrics_iterated_hilbert F G reg (n-4)
    dsimp only at w
    have cast : ((n-4 : ℕ) : ℤ) + 4 = n := by omega
    rw [cast] at w
    change 6 * quadricImageEuler i (n : ℤ) = _ at w
    have x := hilbert n hn
    omega
  letI : IsIso g := by
    apply quadrics_closedImmersion_isIso_of_twistEuler p g L ample
    intro n hn
    let E := tensorPowModule W L (n : ℤ)
    letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p E
    letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 5)
    letI : IsLocallyNoetherian W := isLocallyNoetherian_of_isClosedImmersion i
    letI : IsLocallyNoetherian X := isLocallyNoetherian_of_isClosedImmersion g
    letI : (T (n : ℤ)).IsCoherent := isCoherent_twistingSheaf_polyGrading k 5 _
    letI : (quadricsTwist i (n : ℤ)).IsCoherent := isCoherent_pullback i _
    letI : (quadricsTwist j (n : ℤ)).IsCoherent := isCoherent_pullback j _
    letI : ((Scheme.Modules.pullback g).obj E).IsCoherent := isCoherent_pullback g _
    let e := quadricsTwistIsoPower i L (Iso.refl L) (n : ℤ)
    let v : (Scheme.Modules.pullback g).obj E ≅ quadricsTwist j (n : ℤ) :=
      (Scheme.Modules.pullback g).mapIso e.symm ≪≫
        (Scheme.Modules.pullbackComp g i).app (T (n : ℤ)) ≪≫
        eqToIso (congrArg (fun a => quadricsTwist a (n : ℤ)) fac)
    have hW : eulerCharacteristic k p E = quadricImageEuler i (n : ℤ) :=
      (eulerCharacteristic_eq_of_iso k p e).symm
    have hX : eulerCharacteristic k (g ≫ p) ((Scheme.Modules.pullback g).obj E) =
        quadricImageEuler j (n : ℤ) := by
      exact (eulerCharacteristic_eq_of_iso k (g ≫ p) v).trans
        (quadrics_euler_congr_map (show g ≫ p = j ≫ projToSpecCoeff k 5 by
          simp only [p, ← Category.assoc, fac]) (quadricsTwist j (n : ℤ)))
    exact hW.trans ((ww n hn).trans hX.symm)
  exact (congrArg Scheme.Hom.ker fac).symm.trans ((Scheme.Hom.ker_comp_of_isIso g i).trans eqI)

/-- For a supplied complete-system polarized closed immersion of an intrinsic
degree-four threefold, the two independent equations cut out its scheme-theoretic
image.  Neither quadric needs to be smooth. -/
theorem degreeFour_image_ideal_of_polarized_closedImmersion [IsAlgClosed k] [CharZero k]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (degree : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4)
    (j : X ⟶ Proj (polyGrading k 5)) [IsClosedImmersion j]
    (triangle : j ≫ projToSpecCoeff k 5 = s) (e : quadricsTwist j 1 ≅ H)
    (complete : Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k 5) 1))) :
    ∃ v : Fin 2 → polyGrading k 5 2, LinearIndependent k v ∧ IsRegularQuadricPair (v 0) (v 1) ∧
      j.ker = quadricIdeal k (v 0) ⊔ quadricIdeal k (v 1) := by
  letI : IsIntegral X := (inferInstance : IsProjectiveVariety k s).toIsVariety.toIsIntegral
  obtain ⟨v,ind,eqs⟩ := degreeFour_two_equations_of_polarized_map s hd H ample sq degree j triangle e
  have reg := quadrics_regular_of_nondegenerate_image j complete.1 v ind eqs
  refine ⟨v,ind,reg,quadrics_ideal_eq_of_hilbert j (v 0) (v 1) reg (sup_le (eqs 0) (eqs 1)) ?_⟩
  intro n _
  let E := tensorPowModule X H (n : ℤ)
  letI : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s E
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : (twistingSheaf (polyGrading k 5) (n : ℤ)).IsCoherent :=
    isCoherent_twistingSheaf_polyGrading k 5 _
  letI : (quadricsTwist j (n : ℤ)).IsCoherent := isCoherent_pullback j _
  have χ := (indexTwoHilbertStatement_proved k X s hd H ample sq).1 (n : ℤ)
  rw [degree] at χ
  have compare : quadricImageEuler j (n : ℤ) = eulerCharacteristic k s E := by
    exact (quadrics_euler_congr_map triangle (quadricsTwist j (n : ℤ))).trans
      (eulerCharacteristic_eq_of_iso k s (quadricsTwistIsoPower j H e (n : ℤ)))
  rw [compare]
  exact χ

end FanoThreefolds

end
