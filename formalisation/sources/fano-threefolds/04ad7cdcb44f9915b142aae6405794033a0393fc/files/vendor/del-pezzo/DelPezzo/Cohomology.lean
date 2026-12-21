import DelPezzo.CohomologyProposal
import DelPezzo.ContractionCanonical
import MMP.AlgebraicGeometry.Vanishing.AkizukiNakano
import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Stacks.SmallDerivedModel

universe u

namespace DelPezzo

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))

/-- Isomorphic actual sheaves have the same derived-cohomology vanishing. -/
theorem derived_cohomology_subsingleton_iff_of_iso {F G : X.Modules} (e : F ≅ G) (i : ℤ) :
    Subsingleton (Stacks.Duality.derivedCohomologyOverField sX
      ((DerivedCategory.singleFunctor X.Modules 0).obj F) i) ↔
    Subsingleton (Stacks.Duality.derivedCohomologyOverField sX
      ((DerivedCategory.singleFunctor X.Modules 0).obj G) i) :=
  ((derivedGlobalSectionsOver sX ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).mapIso
    ((DerivedCategory.singleFunctor X.Modules 0).mapIso e)).toLinearEquiv.toEquiv.subsingleton_congr

/-- The actual degree-zero relative forms are the structure sheaf. -/
theorem zero_forms_iso_unit :
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials sX) 0 ≅
      SheafOfModules.unit X.ringCatSheaf) :=
  ⟨(SheafOfModules.algebras _ (Scheme.Hom.relativeDifferentials sX)).exteriorPieceZeroIsoUnit⟩

/-- The dual of the structure sheaf is the structure sheaf, by the tensor inverse. -/
theorem unit_iso_dual_unit :
    Nonempty (SheafOfModules.unit X.ringCatSheaf ≅
      Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
        (SheafOfModules.unit X.ringCatSheaf)) :=
  ⟨Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2
    (SheafOfModules.unit X.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
    (Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 _)⟩

/-- The a=0 case of the pinned polymorphic Akizuki--Nakano theorem.
This is a genuine all-universe negative-ample vanishing input. -/
theorem negative_ample_derived_vanishing [CharZero k]
    [AlgebraicGeometry.IsProjectiveVariety k sX] (hsm : MMP.Mori.IsSmoothScheme sX)
    (n : ℕ) (hn : topologicalKrullDim X = n) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (ha : Stacks.Ample.IsAmple X L) (q : ℤ) (hq : q < n) :
    Subsingleton (Stacks.Duality.derivedCohomologyOverField sX
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf L)) q) := by
  have hv := MMP.Mori.subsingleton_derivedCohomologyOverField_exteriorPower_tensor_dualSheaf_of_isAmple
    sX hsm n hn L ha 0 q (by simpa using hq)
  obtain ⟨e0⟩ := zero_forms_iso_unit sX
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf
  let e := (T.mapIso e0).app (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf L) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf L)
  exact (derived_cohomology_subsingleton_iff_of_iso sX e q).1 hv

section Surface

variable [AlgebraicGeometry.IsProjectiveVariety k sX]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- The dual of O(-K) is the actual canonical bundle on the smooth surface. -/
theorem dual_anticanonical_iso_canonical (hsm : MMP.Mori.IsSmoothScheme sX)
    (K : MMP.Mori.Divisor X) (hK : K.IsCanonicalDivisor sX 2) (hc : K.IsCartier) :
    Nonempty (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (-K).divisorialSheaf ≅
      canonicalBundle sX) := by
  obtain ⟨eK⟩ := canonicalDivisor_global_iso sX hsm hK
  let eInv : K.divisorialSheaf ≅
      Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (-K).divisorialSheaf :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2
      (-K).divisorialSheaf K.divisorialSheaf
      (hc.neg.divisorialSheafTensorIso hc ≪≫
        eqToIso (congrArg MMP.Mori.Divisor.divisorialSheaf (neg_add_cancel K)) ≪≫
        MMP.Mori.Divisor.divisorialSheafZeroIso)
  exact ⟨eInv.symm ≪≫ eK⟩

/-- Every positive structure-sheaf cohomology group vanishes, in one all-degree
argument: Akizuki--Nakano in degree 2-i and Serre duality in degree i. -/
theorem structureSheaf_positive_cohomology [CharZero k]
    (hsm : MMP.Mori.IsSmoothScheme sX) (hd : topologicalKrullDim X = 2)
    (hamp : HasAmpleAnticanonicalDivisor sX) (i : ℕ) (hi : 0 < i) :
    Subsingleton (AlgebraicGeometry.cohomologyOverField k sX
      (SheafOfModules.unit X.ringCatSheaf) i) := by
  obtain ⟨K, hK, hneg, ha⟩ := hamp
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K
  letI := hneg.isInvertibleModule_divisorialSheaf
  obtain ⟨eK⟩ := dual_anticanonical_iso_canonical sX hsm K hK hc
  have hv := negative_ample_derived_vanishing sX hsm 2 hd (-K).divisorialSheaf ha
    (2 - (i : ℤ)) (by omega)
  have hω := (derived_cohomology_subsingleton_iff_of_iso sX eK (2 - (i : ℤ))).1 hv
  let U := SheafOfModules.unit X.ringCatSheaf
  let eR := Stacks.SheafOfModules.Invertible.tensorProductRightUnitor
    X.presheaf X.ringCatSheaf.2 (canonicalBundle sX)
  have hωU := (derived_cohomology_subsingleton_iff_of_iso sX eR (2 - (i : ℤ))).2 hω
  have hdual := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor
    sX hsm 2 hd U (i : ℤ)).2 hωU
  obtain ⟨eU⟩ := unit_iso_dual_unit (X := X)
  have hU := (derived_cohomology_subsingleton_iff_of_iso sX eU (i : ℤ)).2 hdual
  exact (cohomology_subsingleton_iff_derived sX U i).2 hU

end Surface

section ConstantsEuler

variable [IsProper sX]

/-- Actual constants: the canonical k -> Gamma(X,O_X) homomorphism is an iso. -/
theorem structureSheaf_global_constants [IsAlgClosed k] [IsIntegral X] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop) := by
  have hb := (MMP.globalSections_isField_and_finite_of_isProper sX).2.1 inferInstance
  letI : IsIso sX.appTop := (ConcreteCategory.isIso_iff_bijective _).2 hb
  infer_instance

/-- H^0(O_X) is k itself, as a vector space, via canonical global constants. -/
theorem structureSheaf_cohomology_zero_equiv [IsAlgClosed k] [IsIntegral X] :
    Nonempty (AlgebraicGeometry.cohomologyOverField k sX
      (SheafOfModules.unit X.ringCatSheaf) 0 ≃ₗ[k] k) := by
  letI := structureSheaf_global_constants sX
  let ρ := ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop).hom
  let U := SheafOfModules.unit X.ringCatSheaf
  let M := (ModuleCat.restrictScalars ρ).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).obj U)
  let φ : k →ₗ[k] M :=
    { toFun := ρ
      map_add' := ρ.map_add
      map_smul' := fun a b => ρ.map_mul a b }
  let e := LinearEquiv.ofBijective φ
    (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop))
  exact ⟨(AlgebraicGeometry.cohomologyOverFieldZeroIsoSections k sX U).toLinearEquiv ≪≫ₗ e.symm⟩

/-- All actual coherent structure-sheaf cohomology is finite-dimensional. -/
theorem structureSheaf_cohomology_finite (i : ℕ) :
    FiniteDimensional k (AlgebraicGeometry.cohomologyOverField k sX
      (SheafOfModules.unit X.ringCatSheaf) i) := by
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k sX
  exact AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isProper k sX _ i

set_option backward.isDefEq.respectTransparency.types false in
/-- The conventional Euler characteristic follows from actual constants and
all-positive-degree vanishing; its alternating sum is supported only at zero. -/
theorem structureSheaf_euler_eq_one [IsAlgClosed k] [IsIntegral X]
    (hv : ∀ i : ℕ, 0 < i → Subsingleton (AlgebraicGeometry.cohomologyOverField k sX
      (SheafOfModules.unit X.ringCatSheaf) i)) :
    letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k sX
    AlgebraicGeometry.eulerCharacteristic k sX (SheafOfModules.unit X.ringCatSheaf) = 1 := by
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k sX
  have hfinite : ∀ i : ℕ, FiniteDimensional k (AlgebraicGeometry.cohomologyOverField k sX
      (SheafOfModules.unit X.ringCatSheaf) i) := structureSheaf_cohomology_finite sX
  obtain ⟨e0⟩ := structureSheaf_cohomology_zero_equiv sX
  have h0 : Module.finrank k (AlgebraicGeometry.cohomologyOverField k sX
      (SheafOfModules.unit X.ringCatSheaf) 0) = 1 :=
    e0.finrank_eq.trans (Module.finrank_self k)
  rw [AlgebraicGeometry.eulerCharacteristic_eq_finsum k sX
    (SheafOfModules.unit X.ringCatSheaf)]
  have hs := finsum_eq_single
    (fun i : ℕ => (-1 : ℤ) ^ i * (Module.finrank k (AlgebraicGeometry.cohomologyOverField
      k sX (SheafOfModules.unit X.ringCatSheaf) i) : ℤ)) 0
    (by
      intro i hi
      letI := hv i (Nat.pos_of_ne_zero hi)
      simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])
  rw [hs, h0]
  simp

end ConstantsEuler

/-- The entire book Proposition 2.6, at the unchanged arbitrary-universe
statement: all positive cohomology vanishes and the conventional chi is one. -/
theorem cohomologyStatement_proved : CohomologyStatement := by
  intro k _ _ _ X sX hX
  letI : AlgebraicGeometry.IsProjectiveVariety k sX := hX.1
  letI : MMP.Mori.IsVariety k sX :=
    ((MMP.Mori.isProjectiveVariety_iff k sX).1 hX.1).1
  letI : Smooth sX := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field sX)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  letI : IsIntegral X := (inferInstance : MMP.Mori.IsVariety k sX).toIsIntegral
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k sX
  intro hamp
  have hv := structureSheaf_positive_cohomology sX
    ((MMP.Mori.isSmoothScheme_iff sX).2 hX.2.1) hX.2.2 hamp
  exact ⟨hv, structureSheaf_euler_eq_one sX hv⟩

end DelPezzo
