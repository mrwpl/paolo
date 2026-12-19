import FanoThreefolds.GenerationSectionCurves
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree
import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Devissage
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.Symmetry
import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
import FanoThreefolds.IntrinsicFixedDivisors

section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f]

/-- A proper subsheaf of the structure sheaf has no nonzero global section if the only
global functions are scalars. Any nonzero scalar factoring through it would split it. -/
theorem fixedCurve_properSubsheaf_noSections
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    {F : C.Modules} (ι : F ⟶ SheafOfModules.unit C.ringCatSheaf) [Mono ι] (proper : ¬ IsIso ι) :
    Module.finrank k (cohomologyOverField k f F 0) = 0 := by
  letI := Scheme.Modules.linearOverBase f
  letI : Functor.Linear k (globalSectionsOver f) := globalSectionsOver_linear_linearOverBase f
  let O := Stacks.Ample.unitModule C
  have rank : Module.finrank k (O ⟶ O) = 1 :=
    (finrank_cohomologyOverField_zero_eq_finrank_hom_unit f O).symm.trans constants
  have one : 𝟙 O ≠ 0 := by
    intro h
    have z := (IsZero.iff_id_eq_zero O).mpr h
    letI : Subsingleton (O ⟶ O) := ⟨z.eq_of_src⟩
    have := Module.finrank_zero_of_subsingleton (R := k) (M := O ⟶ O)
    omega
  have vanish (g : O ⟶ F) : g = 0 := by
    obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one rank one (g ≫ ι)
    by_cases hn : a = 0
    · apply (cancel_mono ι).mp
      simpa [hn] using ha.symm
    · have invScalar : IsIso (a • 𝟙 O) :=
        ⟨⟨a⁻¹ • 𝟙 O, by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hn],
          by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hn]⟩⟩
      letI : IsIso (g ≫ ι) := ha ▸ invScalar
      letI : Epi ι := epi_of_epi g ι
      exact (proper (isIso_of_mono_of_epi ι)).elim
  letI : Subsingleton (O ⟶ F) := ⟨fun g h => (vanish g).trans (vanish h).symm⟩
  exact (finrank_cohomologyOverField_zero_eq_finrank_hom_unit f F).trans Module.finrank_zero_of_subsingleton

/-- On a curve with scalar constants and trivial dualizing sheaf, every proper nonzero
coherent subsheaf of the structure sheaf has negative Euler characteristic. This also
applies to schemes with nilpotents and to subsheaves supported on fewer components. -/
theorem fixedCurve_properSubsheaf_euler_neg (hd : topologicalKrullDim C ≤ 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (duality : Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf))
    {F : C.Modules} [F.IsCoherent] (ι : F ⟶ SheafOfModules.unit C.ringCatSheaf) [Mono ι]
    (proper : ¬ IsIso ι) (nonzero : ¬ IsZero F) : eulerCharacteristic k f F < 0 := by
  letI := Scheme.Modules.linearOverBase f
  letI : Functor.Linear k (globalSectionsOver f) := globalSectionsOver_linear_linearOverBase f
  letI := finiteDimensional_cohomologyOverField_of_isProper k f F 1
  obtain ⟨e⟩ := duality
  have j : ι ≫ e.inv ≠ 0 := by
    intro hz
    have z : ι = 0 := (cancel_mono e.inv).mp (by simpa using hz)
    apply nonzero
    apply (IsZero.iff_id_eq_zero F).mpr
    apply (cancel_mono ι).mp
    simpa using z
  letI : Nontrivial (F ⟶ Stacks.Duality.dualizingSheafOverField f) := ⟨⟨_, _, j⟩⟩
  letI : FiniteDimensional k (F ⟶ Stacks.Duality.dualizingSheafOverField f) :=
    LinearEquiv.finiteDimensional (Stacks.Duality.clauseFiveLinearEquiv f hd F (isQuasicoherent_of_isCoherent F)).symm
  have pos : 0 < Module.finrank k (F ⟶ Stacks.Duality.dualizingSheafOverField f) := Module.finrank_pos
  rw [finrank_hom_dualizingSheafOverField_eq_finrank_cohomologyOverField_one f hd F
    (isQuasicoherent_of_isCoherent F)] at pos
  rw [eulerCharacteristic_eq_sub_of_isZero k f F (isZero_cohomologyOverField_two_le k f hd F),
    fixedCurve_properSubsheaf_noSections f constants ι proper]
  omega

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency.types false

/-- Scalar global functions as an actual isomorphism for the curve situation. -/
theorem fixedConstants_iso {k : Type u} [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (.of k))
    [IsProper f] (constants : Module.finrank k (cohomologyOverField k f
      (SheafOfModules.unit C.ringCatSheaf) 0) = 1) :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
  letI : Algebra k Γ(C, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have rank : Module.finrank k Γ(C, ⊤) = 1 :=
    (finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k f).symm.trans constants
  letI : Nontrivial Γ(C, ⊤) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(algebraMap k Γ(C, ⊤)).injective, fun x => ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one rank (one_ne_zero : (1 : Γ(C, ⊤)) ≠ 0) x
  exact ⟨c, by change algebraMap k Γ(C, ⊤) c = x; simpa only [Algebra.smul_def, mul_one] using hc⟩

/-- Twisting a closed test ideal by an invertible module preserves coherence
on the whole curve, including a nonreduced curve. -/
theorem fixedTest_idealTwistCoherent (S : CohenMacaulayCurveSituation.{u})
    (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L] (Z : S.X.IdealSheafData) :
    (S.idealTwist Z L).IsCoherent :=
  @AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent S.X.toRingedSpace L
    (S.idealSheafModule Z) (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible S.k S.f L)
    (S.isCoherent_idealSheafModule Z)

/-- The Hilbert contribution of a finite closed test is its full scheme length,
also for nonreduced tests on a nonreduced ambient curve. -/
theorem fixedTest_twistedIdealEuler (S : CohenMacaulayCurveSituation.{u})
    (L : S.X.Modules) [hL : Stacks.Ample.IsInvertibleModule S.X L]
    (Z : S.X.IdealSheafData) (dZ : topologicalKrullDim Z.subscheme ≤ 0) :
    letI : (S.idealTwist Z L).IsCoherent := fixedTest_idealTwistCoherent S L Z
    eulerCharacteristic S.k S.f (S.idealTwist Z L) =
      invertibleCurveDegree S.k S.f S.dimension_one.le L + 1 - (genus S.f : ℤ) - S.subschemeDegree Z := by
  let i := Z.subschemeι
  let T := (Scheme.Modules.pullback i).obj L
  letI : Stacks.Ample.IsInvertibleModule Z.subscheme T := isInvertible_pullbackObj i L
  letI : Stacks.SheafOfModules.IsInvertible Z.subscheme.presheaf Z.subscheme.ringCatSheaf.2 T :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
  letI : DiscreteTopology (Z.subscheme : Type u) :=
    Stacks.AlgebraicGeometry.ComponentDegrees.discreteTopology_of_isProper_of_topologicalKrullDim_le_zero
      S.k (i ≫ S.f) dZ
  obtain ⟨t⟩ := Stacks.SheafOfModules.nonempty_iso_unit_of_discreteTopology Z.subscheme T
  let O := SheafOfModules.unit Z.subscheme.ringCatSheaf
  let A := (Scheme.Modules.pushforward i).obj O
  let sw := Stacks.SheafOfModules.Invertible.tensorLeftIsoTensorRight S.X.presheaf S.X.ringCatSheaf.2 L
  let e : S.subschemeRestriction L Z ≅ A := sw.app A ≪≫
    Stacks.AffineClosedUnion.twistPushforwardIso i L ≪≫ (Scheme.Modules.pushforward i).mapIso t
  letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible S.k S.f L
  letI : A.IsCoherent := Stacks.Chow.isCoherent_pushforwardStructureSheaf i
  letI : (S.subschemeRestriction L Z).IsCoherent := Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_of_iso e.symm (inferInstanceAs A.IsCoherent)
  letI := S.isCoherent_idealSheafModule Z
  letI : (S.idealTwist Z L).IsCoherent := fixedTest_idealTwistCoherent S L Z
  have E := S.shortExact_idealTwistι_subschemeRestrictionπ Z L
  have χ := @eulerCharacteristic_add_of_shortExact S.k _ S.X S.f _ _ E
    (inferInstanceAs (S.idealTwist Z L).IsCoherent) (inferInstanceAs L.IsCoherent)
    (inferInstanceAs (S.subschemeRestriction L Z).IsCoherent)
  change eulerCharacteristic S.k S.f L = eulerCharacteristic S.k S.f (S.idealTwist Z L) +
    eulerCharacteristic S.k S.f (S.subschemeRestriction L Z) at χ
  rw [eulerCharacteristic_eq_of_iso S.k S.f e, S.eulerCharacteristic_pushforward_unit_subscheme Z dZ] at χ
  letI := S.isCoherent_unit_ringedSpace
  have deg : invertibleCurveDegree S.k S.f S.dimension_one.le L =
      eulerCharacteristic S.k S.f L - eulerCharacteristic S.k S.f (SheafOfModules.unit S.X.ringCatSheaf) := rfl
  rw [eulerCharacteristic_unit_eq_one_sub_genus S.k S.f S.dimension_one.le] at deg
  omega

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso)

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance fixedTwistingMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f]

/-- Tensor products of coherent sheaves in the curve's actual module category. -/
theorem fixedCurve_tensor_coherent (A B : C.Modules) [A.IsCoherent] [B.IsCoherent] :
    (A ⊗ B).IsCoherent := AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent C.toRingedSpace A B

attribute [local instance] fixedCurve_tensor_coherent

/-- If the Euler characteristic of an ample first twist is negative on a proper curve,
the Euler characteristic before that twist was strictly smaller. Additivity of first
differences and Serre vanishing work for arbitrary coherent modules. -/
theorem fixedCurve_euler_lt_of_negative_ampleTwist
    (hd : topologicalKrullDim C ≤ 1) (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (ample : Scheme.Modules.IsAmple C L) {F : C.Modules} [F.IsCoherent]
    (negative : letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f L
      eulerCharacteristic k f (L ⊗ F) < 0) :
    letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f L
    eulerCharacteristic k f F < eulerCharacteristic k f (L ⊗ F) := by
  letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f L
  let P (n : ℕ) := tensorPowModule C L (n : ℤ)
  letI pinv (n : ℕ) : Stacks.Ample.IsInvertibleModule C (P n) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule C L n
  letI pcoh (n : ℕ) : (P n).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f (P n)
  let a (n : ℕ) := eulerCharacteristic k f (P n ⊗ F)
  let b := eulerCharacteristic k f (L ⊗ F)
  let c := eulerCharacteristic k f F
  change b < 0 at negative
  change c < b
  by_contra! wrong
  have base : a 1 = b :=
    eulerCharacteristic_eq_of_iso k f (whiskerRightIso (tensorPowModuleOneIso C L) F)
  have step (n : ℕ) : a (n+1) + c = a n + b := by
    let e : P n ⊗ L ≅ P (n+1) :=
      whiskerLeftIso (P n) (tensorPowModuleOneIso C L).symm ≪≫
      tensorPowModuleAddIso C L (n : ℤ) 1 ≪≫ eqToIso (congrArg (tensorPowModule C L) (by simp))
    have he := eulerCharacteristic_eq_of_iso k f (whiskerRightIso e F)
    have h := eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCoherent k f hd (P n) L 1 1 F
      inferInstance (fixedCurve_tensor_coherent (P n) F) (fixedCurve_tensor_coherent L F)
      (fixedCurve_tensor_coherent (P n ⊗ L) F)
    change eulerCharacteristic k f ((P n ⊗ L) ⊗ F) = a (n+1) at he
    simp only [Nat.cast_one, Nat.one_mul, one_mul] at h
    change eulerCharacteristic k f ((P n ⊗ L) ⊗ F) + c = a n + b at h
    exact (congrArg (fun x : ℤ => x + c) he.symm).trans h
  have neg (n : ℕ) : a (n+1) < 0 := by
    induction n with
    | zero => simpa only [Nat.zero_add, base] using negative
    | succ n ih =>
      have h := step (n+1)
      omega
  obtain ⟨N,hN⟩ := Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f F L
    (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple C L ample)
  have z : CategoryTheory.Limits.IsZero (cohomologyOverField k f (F ⊗ P (N+1)) 1) :=
    (isZero_cohomologyOverField_iff_isZero_hgroup k f _ 1).2 (hN (N+1) 1 (by omega) (by decide))
  letI := ModuleCat.subsingleton_of_isZero z
  have zdim : Module.finrank k (cohomologyOverField k f (F ⊗ P (N+1)) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have nonneg : 0 ≤ eulerCharacteristic k f (F ⊗ P (N+1)) := by
    rw [eulerCharacteristic_eq_sub_of_isZero k f _ (isZero_cohomologyOverField_two_le k f hd _), zdim]
    simp
  have eqn : a (N+1) = eulerCharacteristic k f (F ⊗ P (N+1)) :=
    eulerCharacteristic_tensorSheaf_comm k f (P (N+1)) F
  exact (not_lt_of_ge nonneg) (eqn ▸ neg N)

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleAddIso tensorPowModuleZeroIso)

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

@[instance_reducible] noncomputable local instance fixedCurveVanishingMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] fixedCurve_tensor_coherent

variable {k : Type u} [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f]

/-- A coherent ideal of colength at most two with positive Euler characteristic after
twisting has vanishing first cohomology after the twist. The numerical hypotheses can
be computed by the ideal sequence, even on a nonreduced curve. -/
theorem fixedCurve_idealTwist_H1_zero (hd : topologicalKrullDim C ≤ 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (duality : Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf))
    (L : C.Modules) [hL : Stacks.Ample.IsInvertibleModule C L] (ample : Scheme.Modules.IsAmple C L)
    (degree : 2 ≤ invertibleCurveDegree k f hd L) (P : C.Modules) [P.IsCoherent]
    (ι : P ⟶ SheafOfModules.unit C.ringCatSheaf) [Mono ι]
    (chiP : -2 ≤ eulerCharacteristic k f P)
    (chiLP : letI := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f L
      0 < eulerCharacteristic k f (L ⊗ P)) :
    IsZero (cohomologyOverField k f ((Scheme.Modules.tensorLeft L).obj P) 1) := by
  classical
  letI := Scheme.Modules.linearOverBase f
  letI : Functor.Linear k (globalSectionsOver f) := globalSectionsOver_linear_linearOverBase f
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  let O : C.Modules := SheafOfModules.unit C.ringCatSheaf
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f L
  obtain ⟨w⟩ := duality
  have eulerO : eulerCharacteristic k f O = 0 := by
    have one := finrank_cohomologyOverField_zero_dualizingSheafOverField_eq_finrank_one_unit f hd
    have zer := finrank_cohomologyOverField_eq_of_iso k f w 0
    have equal : Module.finrank k (cohomologyOverField k f O 0) =
        Module.finrank k (cohomologyOverField k f O 1) := zer.symm.trans one
    exact (eulerCharacteristic_eq_sub_of_isZero k f O (isZero_cohomologyOverField_two_le k f hd O)).trans
      (sub_eq_zero.mpr (congrArg (fun n : ℕ => (n : ℤ)) equal))
  have nonpos {F : C.Modules} [F.IsCoherent] (j : F ⟶ O) [Mono j] : eulerCharacteristic k f F ≤ 0 := by
    by_cases iso : IsIso j
    · exact (eulerCharacteristic_eq_of_iso k f (asIso j)).trans_le eulerO.le
    · have zero := fixedCurve_properSubsheaf_noSections f constants j iso
      have le := eulerCharacteristic_le_finrank_cohomologyOverField_zero k f F (isZero_cohomologyOverField_two_le k f hd F)
      omega
  let N := tensorPowModule C L (-1)
  letI : Stacks.Ample.IsInvertibleModule C N := Stacks.Ample.isInvertibleModule_tensorPowModule C L (-1)
  letI : N.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k f N
  let T := Scheme.Modules.tensorLeft L
  let hLs := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry C.presheaf C.ringCatSheaf.2 L).2 hL
  let hNs := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry C.presheaf C.ringCatSheaf.2 N).2
    (inferInstanceAs (Stacks.Ample.IsInvertibleModule C N))
  letI : T.IsEquivalence :=
    (Stacks.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence _ _ L).mp hLs
  letI (A : C.Modules) [A.IsCoherent] : (T.obj A).IsCoherent := fixedCurve_tensor_coherent L A
  let cancel : T.obj N ≅ O := whiskerRightIso (tensorPowModuleOneIso C L).symm N ≪≫
    tensorPowModuleAddIso C L 1 (-1) ≪≫ tensorPowModuleZeroIso C L
  have inverseLow : eulerCharacteristic k f N ≤ -2 := by
    letI : Stacks.Ample.IsInvertibleModule C (L ⊗ N) :=
      (Stacks.SheafOfModules.isInvertible_schemeTensor C L N hLs hNs).toAlgebraicGeometry
    have hN := invertibleCurveDegree_eq_eulerCharacteristic_sub k f hd N
    have hLN := invertibleCurveDegree_tensorSheaf_eq_add k f hd L N
    have hz := eulerCharacteristic_eq_of_iso k f cancel
    have ht := invertibleCurveDegree_eq_eulerCharacteristic_sub k f hd (L ⊗ N)
    change eulerCharacteristic k f (L ⊗ N) = eulerCharacteristic k f O at hz
    change invertibleCurveDegree k f hd (L ⊗ N) =
      invertibleCurveDegree k f hd L + invertibleCurveDegree k f hd N at hLN
    omega
  have vanish (φ : P ⟶ N) : φ = 0 := by
    by_contra hn
    by_cases inj : Mono φ
    · let j := T.map φ ≫ cancel.hom
      haveI : Mono j := mono_comp _ _
      exact (not_lt_of_ge (nonpos j)) chiLP
    · let K := kernel φ
      let A := Abelian.coimage φ
      let b : A ⟶ N := Abelian.factorThruCoimage φ
      letI : Mono b := inferInstanceAs (Mono (Abelian.factorThruCoimage φ))
      letI : K.IsCoherent := Stacks.AlgebraicGeometry.ProperMapping.isCoherent_kernel_modules inferInstance inferInstance φ
      letI : A.IsCoherent := isCoherent_coimage inferInstance inferInstance φ
      let jK : K ⟶ O := kernel.ι φ ≫ ι
      letI : Mono jK := mono_comp _ _
      have nzK : ¬ IsZero K := fun z => inj (Preadditive.mono_of_kernel_zero (z.eq_of_src _ _))
      have properK : ¬ IsIso jK := by
        intro invertible
        letI : IsIso (kernel.ι φ ≫ ι) := invertible
        letI : Epi ι := epi_of_epi (kernel.ι φ) ι
        letI : IsIso ι := isIso_of_mono_of_epi ι
        letI : IsIso (kernel.ι φ) := IsIso.of_isIso_comp_right (kernel.ι φ) ι
        exact hn ((cancel_epi (kernel.ι φ)).mp (by simp))
      have negK := fixedCurve_properSubsheaf_euler_neg f hd constants ⟨w⟩ jK properK nzK
      let seq := ShortComplex.mk (kernel.ι φ) (Abelian.coimage.π φ) (cokernel.condition _)
      have sex : seq.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
      have sum := eulerCharacteristic_add_of_shortExact k f sex
      change eulerCharacteristic k f P = eulerCharacteristic k f K + eulerCharacteristic k f A at sum
      have lower : -1 ≤ eulerCharacteristic k f A := by omega
      let j : T.obj A ⟶ O := T.map b ≫ cancel.hom
      letI : Mono j := mono_comp _ _
      by_cases full : IsIso j
      · letI : IsIso (T.map b ≫ cancel.hom) := full
        letI : IsIso (T.map b) := IsIso.of_isIso_comp_right (T.map b) cancel.hom
        letI : IsIso b := isIso_of_reflects_iso b T
        have eA := eulerCharacteristic_eq_of_iso k f (asIso b)
        omega
      · have nzA : ¬ IsZero A := by
          intro z
          apply hn
          rw [← Abelian.coimage.fac φ, z.eq_of_src (Abelian.factorThruCoimage φ) 0, comp_zero]
        have nzT : ¬ IsZero (T.obj A) := fun z =>
          nzA ((T.asEquivalence.inverse.map_isZero z).of_iso (T.asEquivalence.unitIso.app A))
        have negT := fixedCurve_properSubsheaf_euler_neg f hd constants ⟨w⟩ j full nzT
        have smaller := fixedCurve_euler_lt_of_negative_ampleTwist f hd L ample (F := A) negT
        change eulerCharacteristic k f (L ⊗ A) < 0 at negT
        omega
  have noHom (g : T.obj P ⟶ Stacks.Duality.dualizingSheafOverField f) : g = 0 := by
    let z := g ≫ w.hom ≫ cancel.inv
    have eqn : z = 0 :=
      (T.map_preimage z).symm.trans ((congrArg T.map (vanish (T.preimage z))).trans (T.map_zero P N))
    apply (cancel_mono (w.hom ≫ cancel.inv)).mp
    simpa only [zero_comp] using eqn
  letI : Subsingleton (T.obj P ⟶ Stacks.Duality.dualizingSheafOverField f) :=
    ⟨fun a b => (noHom a).trans (noHom b).symm⟩
  letI := finiteDimensional_cohomologyOverField_of_isProper k f (T.obj P) 1
  have zero := (finrank_hom_dualizingSheafOverField_eq_finrank_cohomologyOverField_one f hd
    (T.obj P) (isQuasicoherent_of_isCoherent _)).symm.trans Module.finrank_zero_of_subsingleton
  letI := Module.finrank_zero_iff.mp zero
  exact ModuleCat.isZero_of_subsingleton _

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.ProjectiveFromSections (GeneratesStalks)
universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance fixedGenMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- An ample line bundle of degree three on a proper genus-one curve with
scalar constants and trivial dualizing sheaf separates every length-two test,
including when the curve has several components or multiplicities. -/
theorem fixedCurve_separates {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (hd : topologicalKrullDim C = 1)
    (constants : Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1)
    (genusOne : genus f = 1)
    (dual : Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf))
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L] (ample : Scheme.Modules.IsAmple C L)
    (degree : invertibleCurveDegree k f hd.le L = 3) : SurjectsOnDegreeTwo f L := by
  classical
  letI := fixedConstants_iso f constants
  let S : CohenMacaulayCurveSituation := { k := k, X := C, f := f, dimension_one := hd }
  apply S.surjectsOnDegreeTwo_of_forall_isZero_cohomology_idealTwist L
  intro Z hz _ len
  let I := S.idealSheafModule Z
  letI : I.IsCoherent := S.isCoherent_idealSheafModule Z
  let g := Stacks.IdealSheafSequence.divisorIdealMap Z
  have mon : Mono g := inferInstanceAs (Mono (kernel.ι (Stacks.IdealSheafSequence.divisorQuotientMap Z)))
  change genus S.f = 1 at genusOne
  have hI := S.eulerCharacteristic_idealSheafModule Z hz
  have hIL := fixedTest_twistedIdealEuler S L Z hz
  have num : invertibleCurveDegree S.k S.f S.dimension_one.le L = 3 := degree
  rw [genusOne, len] at hI
  rw [genusOne, len, num] at hIL
  apply @fixedCurve_idealTwist_H1_zero S.k _ S.X S.f _ S.dimension_one.le constants dual L _ ample
    (by omega) I (S.isCoherent_idealSheafModule Z) g mon
  · change -2 ≤ eulerCharacteristic S.k S.f (S.idealSheafModule Z)
    rw [hI]; decide
  · change 0 < @eulerCharacteristic S.k _ S.X S.f _ (S.idealTwist Z L)
      (fixedTest_idealTwistCoherent S L Z)
    rw [hIL]; decide

private theorem fixedCurve_separates_of_regularPairData {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsProper f] (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (ample : Scheme.Modules.IsAmple C L)
    (duality : Nonempty (Stacks.Duality.dualizingSheafOverField f ≅ SheafOfModules.unit C.ringCatSheaf))
    (curve : ∃ d : topologicalKrullDim C = 1,
      Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 0) = 1 ∧
      Module.finrank k (cohomologyOverField k f (SheafOfModules.unit C.ringCatSheaf) 1) = 1 ∧
      genus f = 1 ∧ invertibleCurveDegree k f d.le L = 3) : SurjectsOnDegreeTwo f L := by
  obtain ⟨dimC, constants, _, genusOne, degree⟩ := curve
  exact fixedCurve_separates f dimC constants genusOne duality L ample degree

/-- Every regular pair of fundamental sections has a degree-three polarization
separating length two on its entire curve, with surjective restrictions from X. -/
theorem fixedRegularPair_separates {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2 z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      SurjectsOnDegreeTwo (C.subschemeι ≫ D.subschemeι ≫ s) ((Scheme.Modules.pullback C.subschemeι).obj G) := by
  intro D G z reg
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  intro C
  let q := C.subschemeι ≫ D.subschemeι ≫ s
  let L := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  have regt : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t :=
    (recognitionFundamentalMemberRestriction s hd H ample sq cube t ht).1
  have ampleG : Scheme.Modules.IsAmple D.subscheme G :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion D.subschemeι H ample
  have ampleL : Scheme.Modules.IsAmple C.subscheme L :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion C.subschemeι G ampleG
  exact fixedCurve_separates_of_regularPairData q L ampleL
    (regularPairDualizingTrivial s hd H sq t regt z reg)
    (recognitionRegularSectionCurve s hd H ample sq cube t regt z reg)

/-- The actual global sections of the original ample polarization generate every
stalk under the intrinsic cubic hypotheses. -/
theorem intrinsicCubicGlobalGeneration_proved : IntrinsicCubicGlobalGenerationStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample sq cube
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have rank := recognitionSectionCount s hd H ample sq cube
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a : Γ(H, ⊤))
  have ht : t.eval (op ⊤) ≠ 0 := (Stacks.SheafOfModules.sectionsOfTop_eval_top H a).trans_ne ha
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have first := recognitionFundamentalMemberRestriction s hd H ample sq cube t ht
  have free := intrinsicCubicNoFixedDivisor_proved k X s hd H ample sq cube
  obtain ⟨b, _, reg⟩ := fixedCartier_regularSection s hd H ⟨a,ha⟩ free D first.2.1
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let L := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  have both := recognitionFundamentalIntersectionRestriction s hd H ample sq cube t ht z reg
  have sep := fixedRegularPair_separates s hd H ample sq cube t ht z reg
  have gen := generatesStalks_id_of_surjectsOnDegreeTwo (C.subschemeι ≫ D.subschemeι ≫ s) L sep
  exact recognitionGenerates_of_member H _ first.2.2.1
    (recognitionGenerates_of_member G _ both.2.1.of_comp gen)

end FanoThreefolds

end
