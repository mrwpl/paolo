import Negativity.ProjectiveMapDominant

/-! Comparison of finite-flat geometric rank and affine module rank. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

/-- For a finite flat map of affine schemes whose section algebra is free,
Mathlib's geometric rank agrees with the ordinary module rank. -/
theorem affineFiniteFlat_finrank_eq_moduleFinrank
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : X ⟶ Y) [IsFinite g] [Flat g]
    (hfree : letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
      Module.Free Γ(Y, ⊤) Γ(X, ⊤)) (y : Y) :
    g.finrank y =
      letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
      Module.finrank Γ(Y, ⊤) Γ(X, ⊤) := by
  letI : Algebra Γ(Y, ⊤) Γ(X, ⊤) := g.appTop.hom.toAlgebra
  letI : Module.Free Γ(Y, ⊤) Γ(X, ⊤) := hfree
  have hsq : IsPullback X.isoSpec.hom g
      (Spec.map g.appTop) Y.isoSpec.hom :=
    IsPullback.of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality g⟩
  letI : IsFinite (Spec.map g.appTop) :=
    (IsFinite.SpecMap_iff g.appTop).mpr g.finite_appTop
  letI : Flat (Spec.map g.appTop) :=
    (Flat.SpecMap_iff).mpr g.flat_appTop
  have h := Scheme.Hom.finrank_of_isPullback X.isoSpec.hom g
    (Spec.map g.appTop) Y.isoSpec.hom hsq y
  rw [Scheme.Hom.finrank_SpecMap_eq_finrank g.finite_appTop g.flat_appTop] at h
  change g.finrank y = g.appTop.hom.finrank (Y.isoSpec.hom y) at h
  change g.finrank y = Module.rankAtStalk Γ(X, ⊤) (Y.isoSpec.hom y) at h
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  exact h

/-- The affine section algebra of a restricted scheme morphism is the same
module, up to the canonical open-restriction ring isomorphisms, as its
sheaf map on the original open. -/
theorem morphismRestrict_moduleFinrank_eq_app
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    let V := f ⁻¹ᵁ U
    let g := f ∣_ U
    letI : Algebra Γ(U.toScheme, ⊤) Γ(V.toScheme, ⊤) :=
      g.appTop.hom.toAlgebra
    letI : Algebra Γ(Y, U) Γ(X, V) := (f.app U).hom.toAlgebra
    Module.finrank Γ(U.toScheme, ⊤) Γ(V.toScheme, ⊤) =
      Module.finrank Γ(Y, U) Γ(X, V) := by
  let V := f ⁻¹ᵁ U
  let g := f ∣_ U
  letI : Algebra Γ(U.toScheme, ⊤) Γ(V.toScheme, ⊤) :=
    g.appTop.hom.toAlgebra
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.app U).hom.toAlgebra
  let i : Γ(U.toScheme, ⊤) ≃+* Γ(Y, U) :=
    U.topIso.commRingCatIsoToRingEquiv
  let j : Γ(V.toScheme, ⊤) ≃+* Γ(X, V) :=
    V.topIso.commRingCatIsoToRingEquiv
  apply Algebra.finrank_eq_of_equiv_equiv i j
  have hr := Scheme.Hom.resLE_app_top f (le_rfl : V ≤ f ⁻¹ᵁ U)
  rw [f.resLE_eq_morphismRestrict] at hr
  rw [Scheme.Hom.appLE_eq_app] at hr
  change g.appTop = U.topIso.hom ≫ f.app U ≫ V.topIso.inv at hr
  have hcat : U.topIso.hom ≫ f.app U = g.appTop ≫ V.topIso.hom := by
    rw [hr]
    simp only [Category.assoc, V.topIso.inv_hom_id]
    exact (Category.comp_id (U.topIso.hom ≫ f.app U)).symm
  exact congrArg CommRingCat.Hom.hom hcat

/-- The restriction to either standard chart has a free finite section
algebra, and its geometric rank equals that affine module rank. -/
theorem finiteDominant_projectiveChart_restrict_finrank
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (i : Fin 2)
    (x : (Proj.basicOpen (standardGrading k) (MvPolynomial.X i)).toScheme) :
    (f ∣_ Proj.basicOpen (standardGrading k) (MvPolynomial.X i)).finrank x =
      let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
      let g := f ∣_ U
      letI : Algebra Γ(U.toScheme, ⊤) Γ((f ⁻¹ᵁ U).toScheme, ⊤) :=
        g.appTop.hom.toAlgebra
      Module.finrank Γ(U.toScheme, ⊤) Γ((f ⁻¹ᵁ U).toScheme, ⊤) := by
  letI : Flat f := finiteDominant_projectiveLine_flat f hmap
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  let V := f ⁻¹ᵁ U
  let g := f ∣_ U
  have hU : Nonempty U := by
    exact ⟨⟨projectiveLineGenericPoint k,
      projectiveLineGenericPoint_mem_basicOpen k _ (by simp)⟩⟩
  have hgeneric : genericPoint (projectiveLine k) ∈ U :=
    ((genericPoint_spec (projectiveLine k)).mem_open_set_iff U.isOpen).mpr
      (by simpa using hU)
  letI : Nonempty V := ⟨⟨genericPoint C, by
    change f.base (genericPoint C) ∈ U
    rw [hmap]
    exact hgeneric⟩⟩
  letI : IsAffine U.toScheme :=
    Proj.isAffineOpen_basicOpen (standardGrading k) (MvPolynomial.X i)
      (by
        rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
        exact Submodule.subset_span ⟨i, rfl⟩) (by decide)
  letI : IsAffine V.toScheme := finiteMap_projectiveChart_preimage_affine f i
  letI : IsFinite g := inferInstance
  letI : Flat g := inferInstance
  letI : IsDominant f := isDominant_of_map_genericPoint f hmap
  letI : IsSchemeTheoreticallyDominant f :=
    IsSchemeTheoreticallyDominant.of_isDominant f
  letI : IsSchemeTheoreticallyDominant g :=
    IsSchemeTheoreticallyDominant.of_isPullback
      (isPullback_morphismRestrict f U).flip
  let R := Γ(U.toScheme, ⊤)
  let S := Γ(V.toScheme, ⊤)
  letI : Algebra R S := g.appTop.hom.toAlgebra
  have hinj : Function.Injective (algebraMap R S) := by
    change Function.Injective g.appTop.hom
    exact g.app_injective ⊤
  let e : Γ(projectiveLine k, U) ≃+* R :=
    U.topIso.symm.commRingCatIsoToRingEquiv
  letI : IsPrincipalIdealRing Γ(projectiveLine k, U) :=
    projectiveChartSectionRing_isPID k i
  letI : IsPrincipalIdealRing R :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  letI : IsDomain R := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  let eS : S ≃+* Γ(C, V) := V.topIso.commRingCatIsoToRingEquiv
  letI : IsDomain Γ(C, V) := IsIntegral.component_integral V
  letI : IsDomain S := Function.Injective.isDomain eS.toRingHom eS.injective
  letI : Module.Finite R S := by
    exact RingHom.finite_algebraMap.mp g.finite_appTop
  haveI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  letI : Module.Free R S := inferInstance
  exact affineFiniteFlat_finrank_eq_moduleFinrank g inferInstance x

/-- The constant geometric rank of the global map equals the module rank
of the restricted affine morphism on either standard target chart. -/
theorem finiteDominant_projectiveChart_finrank_eq_restrictModuleFinrank
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (i : Fin 2)
    (x : (Proj.basicOpen (standardGrading k) (MvPolynomial.X i)).toScheme) :
    f.finrank ((Proj.basicOpen (standardGrading k) (MvPolynomial.X i)).ι x) =
      let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
      let g := f ∣_ U
      letI : Algebra Γ(U.toScheme, ⊤) Γ((f ⁻¹ᵁ U).toScheme, ⊤) :=
        g.appTop.hom.toAlgebra
      Module.finrank Γ(U.toScheme, ⊤) Γ((f ⁻¹ᵁ U).toScheme, ⊤) := by
  letI : Flat f := finiteDominant_projectiveLine_flat f hmap
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  have hpb := (isPullback_morphismRestrict f U).flip
  have hrank := Scheme.Hom.finrank_of_isPullback
    (f ⁻¹ᵁ U).ι (f ∣_ U) f U.ι hpb x
  exact hrank.symm.trans (finiteDominant_projectiveChart_restrict_finrank f hmap i x)

/-- The actual weighted-fiber chart algebra has the same rank as the global
finite flat morphism at any point of that chart. -/
theorem finiteDominant_projectiveChart_finrank_eq_moduleFinrank
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (i : Fin 2)
    (x : (Proj.basicOpen (standardGrading k) (MvPolynomial.X i)).toScheme) :
    f.finrank ((Proj.basicOpen (standardGrading k) (MvPolynomial.X i)).ι x) =
      let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
      let R := Γ(projectiveLine k, U)
      let S := Γ(C, f ⁻¹ᵁ U)
      letI : Algebra R S := (f.app U).hom.toAlgebra
      Module.finrank R S := by
  let U := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  exact (finiteDominant_projectiveChart_finrank_eq_restrictModuleFinrank f hmap i x).trans
    (morphismRestrict_moduleFinrank_eq_app f U)

/-- The two affine charts of a finite dominant map to the projective line
have the same generic finite-module rank. Both are compared at the one
generic point of the actual target. -/
theorem finiteDominant_projectiveChart_moduleFinrank_eq
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (i j : Fin 2) :
    let Ui := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
    let Uj := Proj.basicOpen (standardGrading k) (MvPolynomial.X j)
    letI : Algebra Γ(projectiveLine k, Ui) Γ(C, f ⁻¹ᵁ Ui) :=
      (f.app Ui).hom.toAlgebra
    letI : Algebra Γ(projectiveLine k, Uj) Γ(C, f ⁻¹ᵁ Uj) :=
      (f.app Uj).hom.toAlgebra
    Module.finrank Γ(projectiveLine k, Ui) Γ(C, f ⁻¹ᵁ Ui) =
      Module.finrank Γ(projectiveLine k, Uj) Γ(C, f ⁻¹ᵁ Uj) := by
  let Ui := Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  let Uj := Proj.basicOpen (standardGrading k) (MvPolynomial.X j)
  have hUi : Nonempty Ui := ⟨⟨projectiveLineGenericPoint k,
    projectiveLineGenericPoint_mem_basicOpen k _ (by simp)⟩⟩
  have hUj : Nonempty Uj := ⟨⟨projectiveLineGenericPoint k,
    projectiveLineGenericPoint_mem_basicOpen k _ (by simp)⟩⟩
  have hηi : genericPoint (projectiveLine k) ∈ Ui :=
    ((genericPoint_spec (projectiveLine k)).mem_open_set_iff Ui.isOpen).mpr
      (by simpa using hUi)
  have hηj : genericPoint (projectiveLine k) ∈ Uj :=
    ((genericPoint_spec (projectiveLine k)).mem_open_set_iff Uj.isOpen).mpr
      (by simpa using hUj)
  let xi : Ui.toScheme := ⟨genericPoint (projectiveLine k), hηi⟩
  let xj : Uj.toScheme := ⟨genericPoint (projectiveLine k), hηj⟩
  have hi := finiteDominant_projectiveChart_finrank_eq_moduleFinrank f hmap i xi
  have hj := finiteDominant_projectiveChart_finrank_eq_moduleFinrank f hmap j xj
  exact hi.symm.trans hj

end Negativity
