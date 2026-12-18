import StacksFrontier.AlgebraicGeometry.NormInvertible.BaseChange
import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackPower
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import StacksFrontier.AlgebraicGeometry.PicardGroup.TensorPower
import StacksFrontier.AlgebraicGeometry.SemistableReduction.CyclicCover.ChartRingRegular
import FanoThreefolds.PanelEDoubleQuadricGeometry
import StacksFrontier.AlgebraicGeometry.Divisors.EtaDerivedBerthelotOgus
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapStructureSheaf
import FanoThreefolds.PanelBRestartBoundCombined
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafPullback
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple
import FanoThreefolds.RecognitionSectionsIntersection
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.GlobalFunctions
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGenericMember

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass pullbackPicardHom_comp_apply)

universe u

namespace FanoThreefolds.PanelE

/-- The canonical norm on integral Picard groups for an everywhere rank-two finite morphism. -/
noncomputable def quadricNorm {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2] : X.picardGroup →+ Y.picardGroup :=
  (normPicardData f 2 (finiteLocallyFreeNormOfRank f 2 (by decide)).1).picardMap

theorem quadricNorm_pull {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2] (c : Y.picardGroup) :
    quadricNorm f (pullbackPicardHom f c) = (2:ℤ) • c := by
  obtain ⟨L,i,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf c
  letI := i
  exact (congrArg (quadricNorm f) (pullbackPicardHom_picardClass f L i)).trans
    ((hasNormPullbackPower_normPicardData f 2 (finiteLocallyFreeNormOfRank f 2 (by decide)).1 L i).trans
      (Stacks.SheafOfModules.picardClass_tensorPower Y.presheaf Y.ringCatIsSheaf L 2))

theorem quadricNorm_baseChange {X Y T B : Scheme.{u}} (π : X ⟶ Y) (f : T ⟶ B)
    (t : T ⟶ X) (b : B ⟶ Y) [IsFinite π] [IsFinite f]
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2] [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2]
    (sq : IsPullback t f π b) (c : X.picardGroup) :
    pullbackPicardHom b (quadricNorm π c) = quadricNorm f (pullbackPicardHom t c) := by
  obtain ⟨L,i,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  letI := i
  let M := (Scheme.Modules.pullback t).obj L
  let iM := Stacks.Divisors.isInvertible_modulePullback_of_isInvertible t L i
  let N := (finiteLocallyFreeNormOfRank π 2 (by decide)).1
  let N' := (finiteLocallyFreeNormOfRank f 2 (by decide)).1
  have left := normPicardData_picardMap_picardClass π N L i
  have right := normPicardData_picardMap_picardClass f N' M iM
  have base := pullbackPicardClass_normInvertible_baseChange π f t b 2 (by decide) sq L i
  exact (congrArg (pullbackPicardHom b) left).trans
    ((pullbackPicardHom_picardClass b _ _).trans (base.trans
      (right.symm.trans (congrArg (quadricNorm f) (pullbackPicardHom_picardClass t L i).symm))))

/-- If the branch base change is an infinitesimal thickening of the branch and neither
restriction loses line bundles, the norm followed by pullback is multiplication by two. -/
theorem twice_eq_pull_norm_of_ramification {X Y T B R : Scheme.{u}} (π : X ⟶ Y) (t : T ⟶ X)
    (f : T ⟶ B) (b : B ⟶ Y) (r : R ⟶ T) (sq : IsPullback t f π b) [IsFinite π]
    [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2] [IsIso (r ≫ f)]
    (small : Function.Injective (pullbackPicardHom r))
    (lef : Function.Injective (pullbackPicardHom (r ≫ t))) (c : X.picardGroup) :
    (2:ℤ) • c = pullbackPicardHom π (quadricNorm π c) := by
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2 :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback sq
  letI : IsFinite f := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank f 2
  let e := asIso (r ≫ f)
  let x := pullbackPicardHom (r ≫ t) c
  let y := pullbackPicardHom e.inv x
  have reduce : pullbackPicardHom (r ≫ f) y = x := by
    change pullbackPicardHom e.hom (pullbackPicardHom e.inv x) = x
    rw [← pullbackPicardHom_comp_apply, e.hom_inv_id, Stacks.SheafOfModules.pullbackPicardHom_id] <;> rfl
  have thick : pullbackPicardHom t c = pullbackPicardHom f y := small (by
    rw [← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply]
    exact reduce.symm)
  have norm := quadricNorm_baseChange π f t b sq c
  rw [thick, quadricNorm_pull] at norm
  apply lef
  have comm : (r ≫ t) ≫ π = (r ≫ f) ≫ b := by simp only [Category.assoc, sq.w]
  calc
    pullbackPicardHom (r ≫ t) ((2:ℤ) • c) = (2:ℤ) • x := map_zsmul _ _ _
    _ = (2:ℤ) • pullbackPicardHom (r ≫ f) y := congrArg (fun a => (2:ℤ) • a) reduce.symm
    _ = pullbackPicardHom (r ≫ f) ((2:ℤ) • y) := (map_zsmul _ _ _).symm
    _ = pullbackPicardHom (r ≫ f) (pullbackPicardHom b (quadricNorm π c)) :=
      congrArg (pullbackPicardHom (r ≫ f)) norm.symm
    _ = pullbackPicardHom ((r ≫ f) ≫ b) (quadricNorm π c) :=
      (pullbackPicardHom_comp_apply (r ≫ f) b _).symm
    _ = pullbackPicardHom (r ≫ t) (pullbackPicardHom π (quadricNorm π c)) :=
      (congrArg (fun g => pullbackPicardHom g (quadricNorm π c)) comm.symm).trans
        (pullbackPicardHom_comp_apply (r ≫ t) π _)

end FanoThreefolds.PanelE

end

section

open Polynomial
universe u
namespace FanoThreefolds.PanelE

/-- On a rank-two chart the reduced ramification is the base branch, via the actual
inclusion of constant polynomials. Its local generator is a nonzerodivisor. -/
theorem quadric_ramification_chart {A B : Type u} [CommRing A] [CommRing B]
    (a : A) (φ : A[X] →+* B) (sur : Function.Surjective φ)
    (ker : RingHom.ker φ = Ideal.span {Polynomial.X^2 - C a})
    (reg : a ∈ nonZeroDivisors A) (red : (Ideal.span {a}).IsRadical) :
    let t := φ Polynomial.X
    IsRegular t ∧ φ (C a) = t^2 ∧ (Ideal.span {t^2}).radical = Ideal.span {t} ∧
      ∃ e : A ⧸ Ideal.span {a} ≃+* B ⧸ Ideal.span {t},
        ∀ q : A, e (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (φ (C q)) := by
  intro t
  let p := Polynomial.X^2 - C a
  let V := AdjoinRoot p
  let z := AdjoinRoot.root p
  let h : V ≃+* B := (Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective sur)
  have hmk (f : A[X]) : h (AdjoinRoot.mk p f) = φ f := by
    change (RingHom.quotientKerEquivOfSurjective sur)
      ((Ideal.quotEquivOfEq ker.symm) (Ideal.Quotient.mk _ f)) = _
    rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  have hz : h z = t := hmk _
  have hc (r : A) : h (AdjoinRoot.of p r) = φ (C r) := hmk _
  let h' := Ideal.quotientEquiv (Ideal.span {z}) (Ideal.span {t}) h
    (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun w : B => Ideal.span {w}) hz.symm)
  let e := (Stacks.CyclicCover.quotRootEquiv a (by decide : (2:ℕ) ≠ 0)).symm.trans h'
  have ev (q : A) : e (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (φ (C q)) := by
    change h' (Ideal.Quotient.mk (Ideal.span {z}) (AdjoinRoot.of p q)) = _
    exact (Ideal.quotientEquiv_mk _ _ h _ _).trans (congrArg (Ideal.Quotient.mk _) (hc q))
  have hreg := Stacks.CyclicCover.root_mem_nonZeroDivisors a (by decide : (2:ℕ) ≠ 0) reg
  have tReg : IsRegular t := by
    apply isRegular_iff_mem_nonZeroDivisors.2
    rw [← hz, ← MulEquivClass.map_nonZeroDivisors h]
    exact Submonoid.mem_map_of_mem _ hreg
  have powers := congrArg h (Stacks.CyclicCover.root_pow_eq (n := 2) a)
  have tEq : φ (C a) = t^2 := (hc a).symm.trans (powers.symm.trans ((map_pow h z 2).trans (congrArg (· ^ 2) hz)))
  have tRad : (Ideal.span {t}).IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced] at red ⊢
    letI := red
    exact isReduced_of_injective e.symm.toRingHom e.symm.injective
  refine ⟨tReg,tEq,?_,e,ev⟩
  rw [← Ideal.span_singleton_pow, Ideal.radical_pow _ (by decide : (2:ℕ) ≠ 0), tRad.radical]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

variable {k : Type u} [Field k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (π : X ⟶ Q) (b : Γ(restrictedTwist j 4, ⊤))

attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

set_option maxRecDepth 6000 in
/-- The equation on every base affine chart applies to the supplied morphism itself because
its structure algebra is identified as a sheaf of algebras over Q. -/
theorem doubleQuadricSuppliedChart [IsIntegral Q] (hb : b ≠ 0) (alg : HasDoubleQuadricAlgebra j π b) (x : Q) :
    ∃ (U : Q.affineOpens) (_ : x ∈ U.1) (a : Γ(Q,U.1)) (φ : Γ(Q,U.1)[X] →+* Γ(X,π ⁻¹ᵁ U.1)),
      Function.Surjective φ ∧ φ.comp C = (π.app U.1).hom ∧ RingHom.ker φ = Ideal.span {Polynomial.X ^ 2 - C a} ∧
        (doubleQuadricBranchIdeal j b).ideal U = Ideal.span {a} := by
  let N := restrictedTwist j (-2)
  let σ := doubleQuadricPairing j b
  obtain ⟨U,hx,a,φ,sur,hC,ker,ideal⟩ := MMP.Mori.exists_cyclicCover_chart N 2 σ x
  let A := MMP.Mori.cyclicCoverAlgebra N 2 σ
  let B := Stacks.AffineAlgebraEquivalence.pushforwardAlgebra π
  let e : A ≅ B := alg.some.symm
  let f : Γ(DoubleQuadricCover j b, (doubleQuadricProjection j b) ⁻¹ᵁ U.1) →+* Γ(X,π ⁻¹ᵁ U.1) :=
    (e.hom.right.hom.app (op U.1)).hom
  have bij : Function.Bijective f := Function.bijective_iff_has_inverse.2
    ⟨(e.inv.right.hom.app (op U.1)).hom,
     fun c => congrArg (fun h : A ⟶ A => (h.right.hom.app (op U.1)).hom c) e.hom_inv_id,
     fun c => congrArg (fun h : B ⟶ B => (h.right.hom.app (op U.1)).hom c) e.inv_hom_id⟩
  refine ⟨U,hx,a,f.comp φ,bij.2.comp sur,?_,(RingHom.ker_comp_of_injective _ bij.1).trans ker,?_⟩
  · apply RingHom.ext
    intro c
    change f (φ (C c)) = (π.app U.1).hom c
    refine (congrArg f (RingHom.congr_fun hC c)).trans ?_
    exact congrArg (fun h : Q.sheaf ⟶ B.right => (h.hom.app (op U.1)).hom c) (Under.w e.hom)
  · exact (doubleSolid_affineIdealEq (doubleQuadricBranchAgreement j b hb).symm U).trans ideal

/-- The cartesian closed fibre over the branch is the Cartier double of its reduction on X. -/
theorem doubleQuadricRamificationCharts [IsIntegral Q] [IsAffineHom π]
    (hb : b ≠ 0) (alg : HasDoubleQuadricAlgebra j π b)
    [IsReduced (doubleQuadricBranchIdeal j b).subscheme] (x : Q) :
    let D := doubleQuadricBranchIdeal j b
    let M := D.comap π
    let R := M.radical
    ∃ (U : Q.affineOpens) (_ : x ∈ U.1),
      let V : X.affineOpens := ⟨π ⁻¹ᵁ U.1, U.2.preimage π⟩
      ∃ z : Γ(X,V.1), IsRegular z ∧ R.ideal V = Ideal.span {z} ∧ M.ideal V = (R.ideal V)^2 ∧
        ∃ e : Γ(Q,U.1) ⧸ D.ideal U ≃+* Γ(X,V.1) ⧸ R.ideal V,
          ∀ a : Γ(Q,U.1), e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (π.app U.1 a) := by
  intro D M R
  obtain ⟨U,hx,a,φ,sur,hC,ker,ideal⟩ := doubleQuadricSuppliedChart j π b hb alg x
  refine ⟨U,hx,?_⟩
  intro V
  have hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero (restrictedTwist j 4) b hb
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

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE

/-- A map of closed schemes over an affine cover is an isomorphism if the given affine
quotient isomorphisms carry every base function to its actual pullback. -/
private theorem isIso_branch_map {X Q : Scheme.{u}} (π : X ⟶ Q) [IsAffineHom π]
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

variable {k : Type u} [Field k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (π : X ⟶ Q) (b : Γ(restrictedTwist j 4, ⊤))
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible

/-- The reduced preimage of the branch on the original supplied cover is an effective Cartier
divisor and is isomorphic to the original branch; the entire fibre product is its double. -/
theorem doubleQuadricRamification [IsIntegral Q] [IsAffineHom π]
    (hb : b ≠ 0) (alg : HasDoubleQuadricAlgebra j π b) [IsReduced (doubleQuadricBranchIdeal j b).subscheme] :
    let D := doubleQuadricBranchIdeal j b
    let M := D.comap π
    let R := M.radical
    let z := Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.le_radical M)
    let f := Scheme.IdealSheafData.subschemeMap M D π (D.le_map_comap π)
    Stacks.Divisors.IsEffectiveCartierDivisor R ∧ M = R^2 ∧ IsIso (z ≫ f) := by
  intro D M R z f
  classical
  choose U hx r reg rIdeal square e ev using doubleQuadricRamificationCharts j π b hb alg
  let V : Q → X.affineOpens := fun x => ⟨π ⁻¹ᵁ (U x).1,(U x).2.preimage π⟩
  have cover : ⨆ x : Q, (V x).1 = ⊤ :=
    eq_top_iff.2 fun y _ => Opens.mem_iSup.2 ⟨π y,hx (π y)⟩
  have cart : Stacks.Divisors.IsEffectiveCartierDivisor R :=
    Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen R fun y =>
      ⟨(V (π y)).1,(V (π y)).2,hx (π y),r (π y),reg (π y),rIdeal (π y)⟩
  refine ⟨cart,Scheme.IdealSheafData.ext_of_iSup_eq_top V cover (fun x => ?_),?_⟩
  · exact (square x).trans (show (R^2).ideal (V x) = (R.ideal (V x))^2 from
      Submodule.toSubMulAction_inj.mp rfl).symm
  · apply isIso_branch_map π D R (z ≫ f)
    · dsimp [z,f]
      rw [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, Scheme.IdealSheafData.inclusion_subschemeι_assoc]
    · intro x
      exact ⟨U x,hx x,e x,ev x⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible doubleQuadricPullInvertible

variable {k : Type u} [Field k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (π : X ⟶ Q)
  (b : Γ(restrictedTwist j 4, ⊤))

/-- The given nonzero quartic is a regular section and its divisor line is its original quartic twist. -/
noncomputable def doubleQuadricBranchLine [IsIntegral Q] (hb : b ≠ 0) :
    restrictedTwist j 4 ≅ Stacks.Divisors.divisorSheaf (doubleQuadricBranchIdeal j b) := by
  let L := restrictedTwist j 4
  let t := Stacks.PresheafOfModules.sectionOfTop L.val b
  have ht : t.eval (op ⊤) = b := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  let reg := isRegularSection_of_eval_top_ne_zero (X := Q) L t (ht.trans_ne hb)
  exact invertibleSheafIsoZeroSchemeOfIsRegularSection L t reg ≪≫
    eqToIso (congrArg Stacks.Divisors.divisorSheaf (congrArg (zeroScheme Q L) ht))

/-- For the actual ramification ideal, the square of its divisor line is the pulled-back quartic line. -/
noncomputable def doubleQuadricRamificationSquare [IsIntegral Q] [Flat π] (hb : b ≠ 0)
    (R : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor R]
    (square : (doubleQuadricBranchIdeal j b).comap π = R^2) :
    Stacks.Ample.tensorPowModule X (Stacks.Divisors.divisorSheaf R) 2 ≅ doubleQuadricTwist j π 4 := by
  let D := doubleQuadricBranchIdeal j b
  let L := Stacks.Divisors.divisorSheaf R
  let P := Stacks.Ample.tensorPowModule X L 2
  letI hL : Stacks.Ample.IsInvertibleModule X L := Stacks.Divisors.isInvertible_divisorSheaf R
  letI hP : Stacks.Ample.IsInvertibleModule X P := Stacks.Ample.isInvertibleModule_tensorPowModule X L 2
  letI hD : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero (restrictedTwist j 4) b hb
  letI : Stacks.Divisors.IsPullbackDefined π D := Stacks.Divisors.isPullbackDefined_of_flat π D hD
  let line : doubleQuadricTwist j π 4 ≅ Stacks.Divisors.divisorSheaf (R^2) :=
    (Scheme.Modules.pullback π).mapIso (doubleQuadricBranchLine j b hb) ≪≫
      Stacks.Divisors.invertibleSheafPullbackIso π D ≪≫ eqToIso (congrArg Stacks.Divisors.divisorSheaf square)
  have c : X.picardClass P hP = Stacks.Divisors.picardClass (R^2) :=
    (PanelB.DegreeBound.amplePower_picardClass L 2).trans (Stacks.Divisors.picardClass_pow R 2).symm
  exact ((X.picardClass_eq_iff _ _ _ _).1 c).some ≪≫ line.symm

theorem doubleQuadricRamificationAmple [IsIntegral Q] [Flat π] (hb : b ≠ 0)
    (R : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor R]
    (square : (doubleQuadricBranchIdeal j b).comap π = R^2)
    (amp : Scheme.Modules.IsAmple X (doubleQuadricTwist j π 1)) :
    Scheme.Modules.IsAmple X (Stacks.Divisors.divisorSheaf R) := by
  let L := Stacks.Divisors.divisorSheaf R
  let H := doubleQuadricTwist j π 1
  letI : Stacks.Ample.IsInvertibleModule X L := Stacks.Divisors.isInvertible_divisorSheaf R
  letI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X H 4) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X H 4
  letI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X L 2) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X L 2
  let e := doubleQuadricRamificationSquare j π b hb R square ≪≫ doubleQuadricTwistPower j π 4
  have ample4 := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 4 (by decide)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 amp)
  exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).2
    ((Stacks.AmplePowers.isAmple_tensorPowModule_iff L 2 (by decide)).2
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).1
        (Scheme.Modules.isAmple_of_iso e.symm ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2 ample4))))

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE

@[instance_reducible] private noncomputable local instance coverBranchTensor (S : Scheme.{u}) :
    MonoidalCategory S.Modules := Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.2
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricCyclicInvertible doubleQuadricPullInvertible

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Q X : Scheme.{u}}
  (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
  (q : Q ⟶ Spec (.of k)) [IsIntegral Q] [IsProjectiveVariety k q] [IsProper q] [Smooth q]

include q in
/-- The actual quartic branch has one-dimensional constants.  This includes nonemptiness,
and follows from the two negative-twist vanishings on the smooth quadric threefold. -/
theorem doubleQuadricBranchConnected (dQ : topologicalKrullDim Q = 3)
    (ample : Scheme.Modules.IsAmple Q (restrictedTwist j 1)) (b : Γ(restrictedTwist j 4,⊤))
    (hb : b ≠ 0) : ConnectedSpace (doubleQuadricBranchIdeal j b).subscheme := by
  let H := restrictedTwist j 1
  let L := restrictedTwist j 4
  let M := restrictedTwist j (-4)
  let t := Stacks.PresheafOfModules.sectionOfTop L.val b
  have ht : t.eval (op ⊤) = b := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have reg := isRegularSection_of_eval_top_ne_zero (X := Q) L t (ht.trans_ne hb)
  let D := zeroScheme Q L (t.eval (op ⊤))
  let i := D.subschemeι
  let O := SheafOfModules.unit D.subscheme.ringCatSheaf
  let g := Scheme.Modules.unitToPushforwardUnit i
  let u : M ⊗ L ≅ 𝟙_ Q.Modules := restrictedTwistProduct j (-4) 4 0 (by decide) ≪≫ restrictedTwistZero j
  let v : L ⊗ M ≅ 𝟙_ Q.Modules := restrictedTwistProduct j 4 (-4) 0 (by decide) ≪≫ restrictedTwistZero j
  have ai := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Q H).1 ample
  letI : Stacks.Ample.IsInvertibleModule Q (Stacks.Ample.tensorPowModule Q H 4) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule Q H 4
  have aL : Scheme.Modules.IsAmple Q L := Scheme.Modules.isAmple_of_iso
    (restrictedTwistIsoPolarizationPower j H (Iso.refl H) 4).symm
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Q _).2
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 4 (by decide) ai))
  have vanish := recognitionNegativeCohomology q dQ L
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Q L).1 aL)
    (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf Q.presheaf Q.ringCatSheaf.property L M v)
  have seq := shortExact_tensorSection_unitToPushforwardUnit Q L t M u reg
  obtain ⟨δ, _, ex1, ex2, _⟩ := exists_cohomologyOverField_longExactSequence k q seq
  have sur : Function.Surjective (cohomologyOverFieldMap k q g 0).hom :=
    fun y => (ex2 0 y).mp ((vanish 1 (by decide)).elim _ _)
  have inj : Function.Injective (cohomologyOverFieldMap k q g 0).hom := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨y,rfl⟩ := (ex1 0 x).mp hx
    rw [(vanish 0 (by decide)).elim y 0]
    exact map_zero _
  letI : IsProper (i ≫ q) := inferInstanceAs (IsProper (D.subschemeι ≫ q))
  have rank : Module.finrank k (cohomologyOverField k (i ≫ q) O 0) = 1 :=
    (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i q O 0).trans
      ((LinearEquiv.ofBijective (cohomologyOverFieldMap k q g 0).hom ⟨inj,sur⟩).finrank_eq.symm.trans
        (recognitionConstantRank q))
  letI := isIso_globalSections_of_finrank_cohomologyOverField_unit_zero_eq_one (i ≫ q) rank
  have conn : ConnectedSpace D.subscheme := connectedSpace_of_isIso_globalSections k (i ≫ q)
  have eqD : D = doubleQuadricBranchIdeal j b := congrArg (zeroScheme Q L) ht
  exact (congrArg (fun J : Q.IdealSheafData => ConnectedSpace J.subscheme) eqD).mp conn

/-- On the actual supplied source the reduced ramification is a nonempty smooth integral
surface, isomorphic over the quadric to its smooth branch, with ample divisor line. -/
theorem doubleQuadricRamificationSurface (π : X ⟶ Q) [IsFinite π] [Flat π]
    (b : Γ(restrictedTwist j 4,⊤)) (hb : b ≠ 0) (alg : HasDoubleQuadricAlgebra j π b)
    (smoothBranch : Smooth ((doubleQuadricBranchIdeal j b).subschemeι ≫ q))
    (dQ : topologicalKrullDim Q = 3) (ampleQ : Scheme.Modules.IsAmple Q (restrictedTwist j 1))
    (ampleX : Scheme.Modules.IsAmple X (doubleQuadricTwist j π 1)) :
    let D := doubleQuadricBranchIdeal j b
    let M := D.comap π
    let R := M.radical
    ∃ h : Stacks.Divisors.IsEffectiveCartierDivisor R, M = R^2 ∧
      Scheme.Modules.IsAmple X (Stacks.Divisors.divisorSheaf R) ∧
      Smooth (R.subschemeι ≫ π ≫ q) ∧ IsIntegral R.subscheme ∧ topologicalKrullDim R.subscheme = 2 := by
  intro D M R
  let r := Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.le_radical M)
  let f := Scheme.IdealSheafData.subschemeMap M D π (D.le_map_comap π)
  letI : Smooth (D.subschemeι ≫ q) := smoothBranch
  letI : ConnectedSpace D.subscheme := doubleQuadricBranchConnected j q dQ ampleQ b hb
  letI : IsProper (D.subschemeι ≫ q) := inferInstance
  letI : IsIntegral D.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (D.subschemeι ≫ q)
  obtain ⟨cart, square, iso⟩ := doubleQuadricRamification j π b hb alg
  letI : Stacks.Divisors.IsEffectiveCartierDivisor R := cart
  letI : IsIso (r ≫ f) := iso
  let e := asIso (r ≫ f)
  have triangle : e.hom ≫ D.subschemeι = R.subschemeι ≫ π := by
    dsimp [e,r,f]
    rw [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, Scheme.IdealSheafData.inclusion_subschemeι_assoc]
  have overBase : R.subschemeι ≫ π ≫ q = e.hom ≫ D.subschemeι ≫ q := by
    rw [← Category.assoc, ← triangle, Category.assoc]
  letI : Smooth (R.subschemeι ≫ π ≫ q) := by rw [overBase]; infer_instance
  letI : ConnectedSpace R.subscheme := (Scheme.homeoOfIso e).connectedSpace_iff.mpr inferInstance
  letI : IsIntegral R.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (R.subschemeι ≫ π ≫ q)
  have dB := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k q D
    (isEffectiveCartierDivisor_zeroScheme_of_ne_zero (restrictedTwist j 4) b hb) (d := 2) dQ
  have dR : topologicalKrullDim R.subscheme = 2 := (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).trans dB
  exact ⟨cart,square,doubleQuadricRamificationAmple j π b hb R square ampleX,inferInstance,inferInstance,dR⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.PanelE
attribute [local instance] doubleQuadricTwistInvertible doubleQuadricPullInvertible

/-- The two restriction tests on the actual ramification divisor suffice for the Picard
generator: norm across the rank-two cover, then saturation using its hyperplane cube. -/
theorem doubleQuadricConclusion_of_branch_restriction {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Q X : Scheme.{u}} (j : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 2) (hF : F.val ≠ 0) (ideal : j.ker = PanelG.quadricThreefoldIdeal k F)
    (smoothQ : Smooth (j ≫ projToSpecCoeff k 4)) (b : Γ(restrictedTwist j 4,⊤)) (hb : b ≠ 0)
    (smoothBranch : Smooth ((doubleQuadricBranchIdeal j b).subschemeι ≫ j ≫ projToSpecCoeff k 4))
    (π : X ⟶ Q) [IsFinite π] [Flat π] (alg : HasDoubleQuadricAlgebra j π b) :
    let D := doubleQuadricBranchIdeal j b
    let M := D.comap π
    let R := M.radical
    (∀ h : R^2 ≤ R, Function.Injective (pullbackPicardHom (Scheme.IdealSheafData.inclusion h))) →
      Function.Injective (pullbackPicardHom R.subschemeι) → DoubleQuadricConclusion j π := by
  intro D M R small lef
  let q := j ≫ projToSpecCoeff k 4
  let s := π ≫ q
  let H := doubleQuadricTwist j π 1
  let A := sheafDual (canonicalBundle s)
  obtain ⟨pQ,sQ,iQ,dQ,properQ,hiQ,_,_,_,aQ,_,_,_,genQ,bijQ,_⟩ :=
    PanelG.smoothQuadricThreefold_proved k Q j F hF ideal smoothQ
  letI : IsProjectiveVariety k q := pQ
  letI : IsProper q := properQ
  letI : Smooth q := sQ
  letI : IsIntegral Q := iQ
  letI : Smooth (D.subschemeι ≫ q) := smoothBranch
  letI : ConnectedSpace D.subscheme := doubleQuadricBranchConnected j q dQ aQ b hb
  letI : IsIntegral D.subscheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (D.subschemeι ≫ q)
  obtain ⟨pX,sX,iX,dX,properX,hiX,hw,ha,can,anti,aH,aA,volH,volA,indexOne⟩ :=
    doubleQuadricPolarizationIndex j F hF ideal smoothQ b hb smoothBranch π alg
  letI : IsProjectiveVariety k s := pX
  letI : IsProper s := properX
  letI : Smooth s := sX
  letI : IsIntegral X := iX
  letI : Stacks.Ample.IsInvertibleModule X H := hiX
  letI : Stacks.Ample.IsInvertibleModule X A := ha
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := doubleQuadricRankTwo j b π alg
  let hH := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 hiX
  let z := Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.le_radical M)
  let f := Scheme.IdealSheafData.subschemeMap M D π (D.le_map_comap π)
  obtain ⟨cart,square,iso⟩ := doubleQuadricRamification j π b hb alg
  letI : IsIso (z ≫ f) := iso
  have thin (I : X.IdealSheafData) (eq : I = R^2) (h : I ≤ R) :
      Function.Injective (pullbackPicardHom (Scheme.IdealSheafData.inclusion h)) := by
    subst I
    exact small h
  have left : Function.Injective (pullbackPicardHom (z ≫ M.subschemeι)) := by
    rw [show z ≫ M.subschemeι = R.subschemeι from
      Scheme.IdealSheafData.inclusion_subschemeι (Scheme.IdealSheafData.le_radical M)]
    exact lef
  have pullH : pullbackPicardHom π (Q.picardClass (restrictedTwist j 1) genQ) = X.picardClass H hH :=
    pullbackPicardHom_picardClass π (restrictedTwist j 1) genQ
  have twice (c : X.picardGroup) : ∃ n : ℤ, (2 : ℤ) • c = n • X.picardClass H hH := by
    obtain ⟨n,hn⟩ := bijQ.surjective (quadricNorm π c)
    change n • Q.picardClass (restrictedTwist j 1) genQ = quadricNorm π c at hn
    refine ⟨n,(twice_eq_pull_norm_of_ramification π M.subschemeι f D.subschemeι z
      (Stacks.Bertini.isPullback_subschemeι_comap D π)
      (thin M square (Scheme.IdealSheafData.le_radical M)) left c).trans ?_⟩
    rw [← hn, map_zsmul, pullH]
  obtain ⟨generator,rho⟩ := picard_of_twice_in_hyperplane s dX H aH aA volH twice
  exact ⟨pX,sX,iX,dX,properX,hiX,hw,ha,can,anti,aH,aA,volH,volA,hH,generator,rho,indexOne⟩

end FanoThreefolds.PanelE

end
