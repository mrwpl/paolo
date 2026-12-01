import Negativity.ProjectiveAffineChartGluing

/-! Naturality of the direct projective affine-chart maps under a scheme
morphism, toward restriction to overlaps of rational regular loci. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem chartCoordinateMap_naturality {k : Type u} [Field k]
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    chartCoordinateMap Y (g.appTop.hom.comp φ) (g.appTop a) =
      g.appTop.hom.comp (chartCoordinateMap X φ a) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [chartCoordinateMap]
  · intro i
    fin_cases i <;> simp [chartCoordinateMap]

theorem reverseChartCoordinateMap_naturality {k : Type u} [Field k]
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    reverseChartCoordinateMap Y (g.appTop.hom.comp φ) (g.appTop b) =
      g.appTop.hom.comp (reverseChartCoordinateMap X φ b) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [reverseChartCoordinateMap]
  · intro i
    fin_cases i <;> simp [reverseChartCoordinateMap]

theorem awayCoordinateEval_naturality {k : Type u} [Field k]
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    g.appTop.hom.comp
      (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)) =
    awayCoordinateEval
      (chartCoordinateMap Y (g.appTop.hom.comp φ) (g.appTop a)) 1 (by simp) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (standardGrading k)
      (X_mem_one (k := k) 0) z
  rw [RingHom.comp_apply, awayCoordinateEval_mk, awayCoordinateEval_mk]
  simp only [one_pow, mul_one]
  exact congrArg (fun f : MvPolynomial (Fin 2) k →+* Γ(Y, ⊤) => f p)
    (chartCoordinateMap_naturality g φ a).symm

/-- The direct `[1:a]` map commutes with arbitrary pullback of its regular
coordinate along a scheme morphism. -/
theorem firstAffineChartMap_naturality {k : Type u} [Field k]
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    g ≫ firstOverlapAffineMap X φ a =
      firstOverlapAffineMap Y (g.appTop.hom.comp φ) (g.appTop a) := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  change g ≫ X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp))) ≫
      Proj.awayι (standardGrading k) (MvPolynomial.X 0)
        (X_mem_one (k := k) 0) (by decide) =
    Y.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (awayCoordinateEval
          (chartCoordinateMap Y (g.appTop.hom.comp φ) (g.appTop a)) 1 (by simp))) ≫
      Proj.awayι (standardGrading k) (MvPolynomial.X 0)
        (X_mem_one (k := k) 0) (by decide)
  rw [← Category.assoc, ← Category.assoc, Scheme.toSpecΓ_naturality]
  rw [← awayCoordinateEval_naturality g φ a]
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc]
  rfl

theorem awayCoordinateEvalAt_second_naturality {k : Type u} [Field k]
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    g.appTop.hom.comp
      (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp)) =
    awayCoordinateEvalAt 1
      (reverseChartCoordinateMap Y (g.appTop.hom.comp φ) (g.appTop b)) 1
      (by simp) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (standardGrading k)
      (X_mem_one (k := k) 1) z
  rw [RingHom.comp_apply, awayCoordinateEvalAt_mk, awayCoordinateEvalAt_mk]
  simp only [one_pow, mul_one]
  exact congrArg (fun f : MvPolynomial (Fin 2) k →+* Γ(Y, ⊤) => f p)
    (reverseChartCoordinateMap_naturality g φ b).symm

/-- The direct `[b:1]` map has the analogous naturality property. -/
theorem secondAffineChartMap_naturality {k : Type u} [Field k]
    {X Y : Scheme.{u}} (g : Y ⟶ X)
    (φ : k →+* Γ(X, ⊤)) (b : Γ(X, ⊤)) :
    g ≫ secondAffineChartMap X φ b =
      secondAffineChartMap Y (g.appTop.hom.comp φ) (g.appTop b) := by
  letI : GradedAlgebra (standardGrading k) := MvPolynomial.gradedAlgebra
  change g ≫ X.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (awayCoordinateEvalAt 1 (reverseChartCoordinateMap X φ b) 1 (by simp))) ≫
      Proj.awayι (standardGrading k) (MvPolynomial.X 1)
        (X_mem_one (k := k) 1) (by decide) =
    Y.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (awayCoordinateEvalAt 1
          (reverseChartCoordinateMap Y (g.appTop.hom.comp φ) (g.appTop b)) 1
          (by simp))) ≫
      Proj.awayι (standardGrading k) (MvPolynomial.X 1)
        (X_mem_one (k := k) 1) (by decide)
  rw [← Category.assoc, ← Category.assoc, Scheme.toSpecΓ_naturality]
  rw [← awayCoordinateEvalAt_second_naturality g φ b]
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc]
  rfl

theorem homOfLE_appTop_topIso_inv
    (C : Scheme.{u}) {U W : C.Opens} (h : W ≤ U) (a : Γ(C, U)) :
    (C.homOfLE h).appTop (U.topIso.inv a) =
      W.topIso.inv (C.presheaf.map (homOfLE h).op a) := by
  have hm : U.topIso.inv ≫ (C.homOfLE h).appTop =
      C.presheaf.map (homOfLE h).op ≫ W.topIso.inv := by
    exact ((C.restrictFunctorΓ).inv.naturality (homOfLE h).op).symm
  exact congrArg (fun f : Γ(C, U) ⟶ Γ(W.toScheme, ⊤) => f a) hm

theorem baseRingHomOnOpen_homOfLE {k : Type u} [Field k]
    {C : Scheme.{u}} (sC : C ⟶ Spec (.of k))
    {U W : C.Opens} (h : W ≤ U) :
    (C.homOfLE h).appTop.hom.comp (baseRingHomOnOpen sC U) =
      baseRingHomOnOpen sC W := by
  change (((Scheme.ΓSpecIso (.of k)).inv ≫ (U.ι ≫ sC).appTop) ≫
    (C.homOfLE h).appTop).hom =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (W.ι ≫ sC).appTop).hom
  rw [Category.assoc, ← Scheme.Hom.comp_appTop]
  rw [← Category.assoc, C.homOfLE_ι]

end Negativity
