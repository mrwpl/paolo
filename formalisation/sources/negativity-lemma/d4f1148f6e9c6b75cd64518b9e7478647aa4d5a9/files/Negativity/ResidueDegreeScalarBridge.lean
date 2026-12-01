import Negativity.RationalMapScalarCompatibility

/-! Identifying affine-open scalar evaluation with the canonical
residue-field action of the curve's structural morphism. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

theorem evaluation_restrict_top
    (C : Scheme.{u}) (U : C.Opens) (x : U) :
    C.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫
      C.evaluation U x x.2 = C.Γevaluation x := by
  change C.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫
    C.presheaf.germ U x x.2 ≫ C.residue x =
      C.presheaf.germ ⊤ x trivial ≫ C.residue x
  rw [← Category.assoc, C.presheaf.germ_res]

theorem openImmersion_appTop_topIso
    (C : Scheme.{u}) (U : C.Opens) :
    U.ι.appTop ≫ U.topIso.hom =
      C.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
  change C.presheaf.map
      (homOfLE (show U.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op ≫
      C.presheaf.map (eqToHom U.ι_image_top.symm).op =
        C.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
  rw [← C.presheaf.map_comp]
  congr 1

theorem baseRingHomOnOpen_evaluation
    {k : Type u} [Field k] (C : Scheme.{u})
    (sC : C ⟶ Spec (.of k)) (U : C.Opens) (x : U) :
    (C.evaluation U x x.2).hom.comp
      (U.topIso.hom.hom.comp (baseRingHomOnOpen sC U)) =
      (C.Γevaluation x).hom.comp
        (((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop).hom) := by
  apply RingHom.ext
  intro r
  have hrest := openImmersion_appTop_topIso C U
  have heval := evaluation_restrict_top C U x
  change C.evaluation U x x.2
      (U.topIso.hom (baseRingHomOnOpen sC U r)) =
    C.Γevaluation x (((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop) r)
  unfold baseRingHomOnOpen
  simp only [Scheme.Hom.comp_appTop]
  change (((((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop) ≫
    U.ι.appTop ≫ U.topIso.hom ≫ C.evaluation U x x.2)) r) =
      ((((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop) ≫
        C.Γevaluation x) r)
  have hcomp : U.ι.appTop ≫ U.topIso.hom ≫
      C.evaluation U x x.2 = C.Γevaluation x := by
    rw [← Category.assoc, hrest, heval]
  simpa only [Category.assoc] using
    congrArg (fun g : Γ(C, ⊤) ⟶ C.residueField x =>
      (((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop ≫ g) r)) hcomp

/-- The degree of a point computed from sections on any containing open
is the genuine residue degree of the structure morphism to `Spec k`. -/
theorem residueDegree_eq_finrank_onOpen
    {k : Type u} [Field k] (C : Scheme.{u})
    (sC : C ⟶ Spec (.of k)) (U : C.Opens) (x : U) :
    letI : Algebra k (C.residueField x) :=
      ((C.evaluation U x x.2).hom.comp
        (U.topIso.hom.hom.comp (baseRingHomOnOpen sC U))).toAlgebra
    sC.residueDegree x = Module.finrank k (C.residueField x) := by
  letI : Algebra k (C.residueField x) :=
    ((C.evaluation U x x.2).hom.comp
      (U.topIso.hom.hom.comp (baseRingHomOnOpen sC U))).toAlgebra
  have hAlg :
      ((C.evaluation U x x.2).hom.comp
        (U.topIso.hom.hom.comp (baseRingHomOnOpen sC U))).toAlgebra =
      Algebra.compHom (C.residueField x)
        ((C.Γevaluation x).hom.comp
          ((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop).hom) := by
    rw [baseRingHomOnOpen_evaluation C sC U x]
    rfl
  have hfin := congrArg
    (fun A : Algebra k (C.residueField x) =>
      @Module.finrank k (C.residueField x) _ _ A.toModule) hAlg
  rw [hfin]
  exact sC.residueDegree_eq_finrank x

/-- The inertia factor in a zero fiber is the actual residue degree of
its geometric point for every map over the specified field. -/
theorem projectiveZero_inertiaDeg_eq_residueDegree
    {k : Type u} [Field k] (C : Scheme.{u})
    (sC : C ⟶ Spec (.of k)) (f : C ⟶ projectiveLine k)
    (hbase : f ≫ projectiveLineStructureMap k = sC)
    (V : C.Opens) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0))
    (x : V)
    (hOver : projectiveZeroIdeal k =
      (hV.primeIdealOf x).asIdeal.comap
        (f.appLE (Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)) V e).hom) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
      (f.appLE T V e).hom.toAlgebra
    (hV.primeIdealOf x).asIdeal.inertiaDeg Γ(projectiveLine k, T) =
      sC.residueDegree x := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let F := (f.appLE T V e).hom
  let φ : k →+* Γ(projectiveLine k, T) :=
    (firstProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) := F.toAlgebra
  let A : Algebra k (C.residueField x) :=
    ((C.evaluation V x x.2).hom.comp (F.comp φ)).toAlgebra
  let B : Algebra k (C.residueField x) :=
    ((C.evaluation V x x.2).hom.comp
      (V.topIso.hom.hom.comp (baseRingHomOnOpen sC V))).toAlgebra
  have hScalar : F.comp φ =
      V.topIso.hom.hom.comp (baseRingHomOnOpen sC V) := by
    have h := firstProjectiveChart_constant_appLE_eq_base f V e
    rw [hbase] at h
    exact h
  have hAlg : A = B := by
    dsimp only [A, B]
    rw [hScalar]
  have hfin : (hV.primeIdealOf x).asIdeal.inertiaDeg Γ(projectiveLine k, T) =
      @Module.finrank k (C.residueField x) _ _ A.toModule :=
    projectiveZero_inertiaDeg_eq_geometricFinrank C V hV x F hOver
  have hres : sC.residueDegree x =
      @Module.finrank k (C.residueField x) _ _ B.toModule :=
    residueDegree_eq_finrank_onOpen C sC V x
  have hfinEq := congrArg
    (fun E : Algebra k (C.residueField x) =>
      @Module.finrank k (C.residueField x) _ _ E.toModule) hAlg
  rw [hfinEq] at hfin
  exact hfin.trans hres.symm

theorem projectiveInfinity_inertiaDeg_eq_residueDegree
    {k : Type u} [Field k] (C : Scheme.{u})
    (sC : C ⟶ Spec (.of k)) (f : C ⟶ projectiveLine k)
    (hbase : f ≫ projectiveLineStructureMap k = sC)
    (V : C.Opens) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1))
    (x : V)
    (hOver : projectiveInfinityIdeal k =
      (hV.primeIdealOf x).asIdeal.comap
        (f.appLE (Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)) V e).hom) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
      (f.appLE T V e).hom.toAlgebra
    (hV.primeIdealOf x).asIdeal.inertiaDeg Γ(projectiveLine k, T) =
      sC.residueDegree x := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let F := (f.appLE T V e).hom
  let φ : k →+* Γ(projectiveLine k, T) :=
    (secondProjectiveChartSectionRingEquiv k).symm.toRingHom.comp Polynomial.C
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) := F.toAlgebra
  let A : Algebra k (C.residueField x) :=
    ((C.evaluation V x x.2).hom.comp (F.comp φ)).toAlgebra
  let B : Algebra k (C.residueField x) :=
    ((C.evaluation V x x.2).hom.comp
      (V.topIso.hom.hom.comp (baseRingHomOnOpen sC V))).toAlgebra
  have hScalar : F.comp φ =
      V.topIso.hom.hom.comp (baseRingHomOnOpen sC V) := by
    have h := secondProjectiveChart_constant_appLE_eq_base f V e
    rw [hbase] at h
    exact h
  have hAlg : A = B := by
    dsimp only [A, B]
    rw [hScalar]
  have hfin : (hV.primeIdealOf x).asIdeal.inertiaDeg Γ(projectiveLine k, T) =
      @Module.finrank k (C.residueField x) _ _ A.toModule :=
    projectiveInfinity_inertiaDeg_eq_geometricFinrank C V hV x F hOver
  have hres : sC.residueDegree x =
      @Module.finrank k (C.residueField x) _ _ B.toModule :=
    residueDegree_eq_finrank_onOpen C sC V x
  have hfinEq := congrArg
    (fun E : Algebra k (C.residueField x) =>
      @Module.finrank k (C.residueField x) _ _ E.toModule) hAlg
  rw [hfinEq] at hfin
  exact hfin.trans hres.symm


end Negativity
