import Negativity.AlgebraicRationalRegular

/-! The first projective coordinate evaluates at the rational function on
its regular locus. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

/-- The first dehomogenized coordinate evaluates at the chosen section. -/
theorem firstProjectiveCoordinateEval_section
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp))
      (firstProjectiveCoordinate k) = a := by
  unfold firstProjectiveCoordinate
  rw [awayCoordinateEval_mk]
  simp

/-- The first dehomogenized constant evaluates through the base map. -/
theorem firstProjectiveConstantEval_section
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) (r : k) :
    (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp))
      (firstProjectiveConstant k r) = φ r := by
  unfold firstProjectiveConstant
  rw [awayCoordinateEval_mk]
  simp [chartCoordinateMap]

/-- Evaluation through the projective affine chart is polynomial evaluation
at the section, with coefficients supplied by the actual base map. -/
theorem firstProjectiveCoordinate_eval_polynomial
    {k : Type u} [Field k] (X : Scheme.{u})
    (φ : k →+* Γ(X, ⊤)) (a : Γ(X, ⊤)) :
    (awayCoordinateEval (chartCoordinateMap X φ a) 1 (by simp)).comp
      (firstProjectiveCoordinateRingEquiv k).symm.toRingHom =
        Polynomial.eval₂RingHom φ a := by
  apply Polynomial.ringHom_ext
  · intro r
    have hc : (firstProjectiveCoordinateRingEquiv k).symm (Polynomial.C r) =
        firstProjectiveConstant k r := by
      apply (firstProjectiveCoordinateRingEquiv k).injective
      rw [RingEquiv.apply_symm_apply]
      exact (firstProjectiveCoordinateEval_C k r).symm
    simp [hc, firstProjectiveConstantEval_section]
  · have hx : (firstProjectiveCoordinateRingEquiv k).symm Polynomial.X =
        firstProjectiveCoordinate k := by
      apply (firstProjectiveCoordinateRingEquiv k).injective
      rw [RingEquiv.apply_symm_apply]
      exact (firstProjectiveCoordinateEval_X k).symm
    simp [hx, firstProjectiveCoordinateEval_section]

/-- The base-field map on an open, followed by its generic germ, agrees
with the base-field action induced from global sections. -/
theorem baseField_germ_onOpen
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) (U : C.Opens)
    [Nonempty U] [Nonempty (⊤ : C.Opens)] :
    (C.germToFunctionField U).hom.comp
      (U.topIso.hom.hom.comp (baseRingHomOnOpen sC U)) =
    (C.germToFunctionField ⊤).hom.comp (baseFieldToGlobalSections sC) := by
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  apply RingHom.ext
  intro r
  have hb := baseRingHomOnOpen_homOfLE sC (show U ≤ ⊤ from le_top)
  have hb' := congrArg (fun f : k →+* Γ(U.toScheme, ⊤) => f r) hb
  have hbase : baseRingHomOnOpen sC ⊤ r =
      (⊤ : C.Opens).topIso.inv (baseFieldToGlobalSections sC r) := by
    rfl
  have hs : (C.germToFunctionField U).hom
      (U.topIso.hom (baseRingHomOnOpen sC U r)) =
      (C.germToFunctionField ⊤).hom
        (baseFieldToGlobalSections sC r) := by
    rw [← hb', RingHom.comp_apply, hbase]
    rw [homOfLE_appTop_topIso_inv]
    have hcancel (z : Γ(C, U)) : U.topIso.hom (U.topIso.inv z) = z := by
      have he := congrArg (fun q : Γ(C, U) ⟶ Γ(C, U) => q z)
        U.topIso.inv_hom_id
      simpa only [ConcreteCategory.comp_apply, Category.id_comp,
        ConcreteCategory.id_apply] using he
    rw [hcancel]
    exact germToFunctionField_restrict C (show U ≤ ⊤ from le_top)
      (baseFieldToGlobalSections sC r)
  simpa only [RingHom.comp_apply] using hs

/-- A nonglobal rational function induces an injective coordinate-ring
map on the first projective chart of its regular locus. -/
theorem rationalFirstChart_eval_injective
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    (sC : C ⟶ Spec (.of k))
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField)
    (hnot : ¬ (letI : Nonempty (⊤ : C.Opens) :=
      ⟨⟨genericPoint C, trivial⟩⟩
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h)) :
    Function.Injective
      (awayCoordinateEval
        (chartCoordinateMap (rationalRegularLocus C h).toScheme
          (baseRingHomOnOpen sC (rationalRegularLocus C h))
          ((rationalRegularLocus C h).topIso.inv
            (rationalRegularSection C h))) 1 (by simp)) := by
  let U := rationalRegularLocus C h
  letI : Nonempty U := ⟨⟨genericPoint C,
    genericPoint_mem_rationalRegularLocus C h⟩⟩
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  letI : Algebra k C.functionField :=
    functionFieldBaseAlgebra C (baseFieldToGlobalSections sC)
  have htrans : Transcendental k h :=
    nonglobal_functionField_transcendental_over_base C sC hnormal h hnot
  let a := U.topIso.inv (rationalRegularSection C h)
  let φ := baseRingHomOnOpen sC U
  let ev := awayCoordinateEval (chartCoordinateMap U.toScheme φ a) 1 (by simp)
  let ρ : Γ(U.toScheme, ⊤) →+* C.functionField :=
    (C.germToFunctionField U).hom.comp U.topIso.hom.hom
  have hbase' : algebraMap k C.functionField =
      (C.germToFunctionField ⊤).hom.comp (baseFieldToGlobalSections sC) := by
    rfl
  have hpoly : (ρ.comp ev).comp
      (firstProjectiveCoordinateRingEquiv k).symm.toRingHom =
      (Polynomial.aeval h).toRingHom := by
    rw [RingHom.comp_assoc, firstProjectiveCoordinate_eval_polynomial]
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      change ρ (φ r) = Polynomial.aeval h (Polynomial.C r)
      rw [Polynomial.aeval_C]
      rw [hbase']
      simpa [ρ, φ, functionFieldBaseAlgebra] using
        congrArg (fun f : k →+* C.functionField => f r)
          (baseField_germ_onOpen C sC U)
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
      change ρ a = Polynomial.aeval h Polynomial.X
      rw [Polynomial.aeval_X]
      change (C.germToFunctionField U).hom
        (U.topIso.hom (U.topIso.inv (rationalRegularSection C h))) = h
      have hc : U.topIso.hom (U.topIso.inv (rationalRegularSection C h)) =
          rationalRegularSection C h := by
        have he := congrArg (fun q : Γ(C, U) ⟶ Γ(C, U) =>
          q (rationalRegularSection C h)) U.topIso.inv_hom_id
        simpa only [ConcreteCategory.comp_apply, Category.id_comp,
          ConcreteCategory.id_apply] using he
      rw [hc]
      exact rationalRegularSection_value C h
  have hinj : Function.Injective ((Polynomial.aeval h).toRingHom) :=
    (transcendental_iff_injective.mp htrans)
  have hev : Function.Injective ev := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := (firstProjectiveCoordinateRingEquiv k).symm.surjective x
    obtain ⟨q, rfl⟩ := (firstProjectiveCoordinateRingEquiv k).symm.surjective y
    have hcomp : Function.Injective
        ((ρ.comp ev).comp (firstProjectiveCoordinateRingEquiv k).symm.toRingHom) := by
      rw [hpoly]
      exact hinj
    have hpq : p = q := hcomp (congrArg ρ hxy)
    exact congrArg (firstProjectiveCoordinateRingEquiv k).symm hpq
  exact hev

end Negativity
