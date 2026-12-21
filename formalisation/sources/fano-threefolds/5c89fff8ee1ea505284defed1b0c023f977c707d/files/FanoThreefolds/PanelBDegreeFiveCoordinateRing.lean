import FanoThreefolds.PanelBEmbeddingQuadrics
import FanoThreefolds.PanelBSectionNormality
import FanoThreefolds.PanelBSectionHilbertSeries
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceTwistCohomology
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.CanonicalTwist
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumSequence
import StacksFrontier.AlgebraicGeometry.Variety.Projective.HyperplaneRegularity
import StacksFrontier.AlgebraicGeometry.Divisors.ProjClosedSubschemeKernel

section
section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection twistTensorIsoTwist)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
@[instance_reducible] noncomputable local instance pfaffianAmbientMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

/-- If the polarization is the restriction of a complete ambient system, generation
of quadratic sections by products implies actual surjectivity of restriction. -/
theorem surjective_tensorSquare_restriction {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (j : X ⟶ Y) (L : Y.Modules) (H : X.Modules)
    (e : (Scheme.Modules.pullback j).obj L ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j L))
    (square : quadraticSectionSpan (j ≫ p) H ⊤ = ⊤) :
    Function.Surjective (pullbackSectionTop j (L ⊗ L)) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j L L
  let t := c ≪≫ (e ⊗ᵢ e)
  let R := ((globalSectionsOverFieldMap k (j ≫ p) t.hom).hom).comp
    (recognitionRestriction p (L ⊗ L) j)
  have lifts (z : Γ(H, ⊤)) :
      ∃ v : Γ(L, ⊤), e.hom.app ⊤ (pullbackSectionTop j L v) = z := by
    obtain ⟨v, hv⟩ := linear (e.inv.app ⊤ z)
    exact ⟨v, (congrArg (e.hom.app ⊤) hv).trans (Scheme.Modules.app_inv_app e.symm ⊤ z)⟩
  have products (v w : Γ(L, ⊤)) : R (polarizationProduct L v w) =
      polarizationProduct H (e.hom.app ⊤ (pullbackSectionTop j L v))
        (e.hom.app ⊤ (pullbackSectionTop j L w)) := by
    have hc : c.hom.app ⊤ (pullbackSectionTop j (L ⊗ L) (polarizationProduct L v w)) =
        polarizationProduct ((Scheme.Modules.pullback j).obj L)
          (pullbackSectionTop j L v) (pullbackSectionTop j L w) :=
      polarizationProduct_pullbackSectionTop j L v w
    exact (congrArg ((e ⊗ᵢ e).hom.app ⊤) hc).trans
      (Stacks.SheafOfModules.tensorSections_tensorMapAt X.sheaf.obj X.ringCatSheaf.property
        (op ⊤) _ H _ H e.hom e.hom (pullbackSectionTop j L v) (pullbackSectionTop j L w))
  have image : quadraticSectionSpan (j ≫ p) H ⊤ ≤ LinearMap.range R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, _, rfl⟩
    obtain ⟨v, hv⟩ := lifts x
    obtain ⟨w, hw⟩ := lifts y
    exact ⟨polarizationProduct L v w, (products v w).trans (congrArg₂ (polarizationProduct H) hv hw)⟩
  have onto := LinearMap.range_eq_top.mp (top_unique (square ▸ image))
  intro z
  obtain ⟨v, hv⟩ := onto (t.hom.app ⊤ z)
  exact ⟨v, Scheme.Modules.hom_app_injective t (op ⊤) hv⟩

theorem degreeFiveRestrictionSurjectiveOfIso {X Y : Scheme.{u}} (j : X ⟶ Y) {A B : Y.Modules}
    (e : A ≅ B) (sur : Function.Surjective (pullbackSectionTop j A)) :
    Function.Surjective (pullbackSectionTop j B) := by
  let q := (Scheme.Modules.pullback j).mapIso e
  intro y
  obtain ⟨x, hx⟩ := sur (q.inv.app ⊤ y)
  refine ⟨e.hom.app ⊤ x, ?_⟩
  exact (pullbackSectionTop_naturality j e.hom x).symm.trans
    ((congrArg (q.hom.app ⊤) hx).trans (Scheme.Modules.app_inv_app q.symm ⊤ y))

set_option maxHeartbeats 600000 in
private noncomputable def originalFieldFormSection (k : Type u) [Field k] (d : ℕ) :
    polyGrading k 6 d →ₗ[k] globalSectionsOverField k (projToSpecCoeff k 6)
      (twistingSheaf (polyGrading k 6) (d : ℤ)) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 6)
  let L : P.Modules := twistingSheaf (polyGrading k 6) (d : ℤ)
  let coeff : globalSectionsOverField k (projToSpecCoeff k 6) L ≅
      Stacks.ProjectiveSpace.Cohomology.twistSectionsModule k 6 (d : ℤ) :=
    (restrictScalarsAppLEIsoCoeffScalar k 6).app ((Stacks.Cohomology.sectionsFunctor P ⊤).obj L)
  exact coeff.inv.hom.comp (Stacks.ProjectiveSpace.Cohomology.degreeSectionLinear k 6 d)

/-- Restriction of degree-d homogeneous polynomials in the seven original variables,
with its actual field-linear action on the pullback sections. -/
noncomputable def degreeFiveFormRestriction {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (d : ℕ) :
    polyGrading k 6 d →ₗ[k] globalSectionsOverField k (j ≫ projToSpecCoeff k 6)
      (degreeFiveTwist j d) :=
  (recognitionRestriction (projToSpecCoeff k 6) (twistingSheaf (polyGrading k 6) (d : ℤ)) j).comp
    (originalFieldFormSection k d)

/-- Evaluation of the actual restriction linear map is pullback of the section of the given form. -/
theorem degreeFiveFormRestriction_apply {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (n : ℕ) (F : polyGrading k 6 n) :
    degreeFiveFormRestriction j n F =
      pullbackSectionTop j (twistingSheaf (polyGrading k 6) (n : ℤ))
        (degreeSection (polyGrading k 6) n F) := rfl

theorem mem_degreeFiveQuadricKernel_iff {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (F : polyGrading k 6 2) :
    F ∈ LinearMap.ker (degreeFiveFormRestriction j 2) ↔ degreeFiveQuadricIdeal F ≤ j.ker :=
  (show (degreeFiveFormRestriction j 2 F = 0) ↔ _ by
    rw [degreeFiveFormRestriction_apply]
    exact (degreeFiveQuadricIdeal_le_ker_iff j F).symm)

/-- For every complete embedding of the supplied polarized degree-five threefold,
quadratic restriction is onto, and its kernel of scheme-theoretic equations has
dimension exactly five. -/
theorem degreeFive_quadratic_equation_kernel {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (degree : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5)
    (primitive : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H hH)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (structureTriangle : j ≫ projToSpecCoeff k 6 = s)
    (e : degreeFiveTwist j 1 ≅ H)
    (complete : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) :
    Function.Surjective (degreeFiveFormRestriction j 2) ∧
      Module.finrank k (LinearMap.ker (degreeFiveFormRestriction j 2)) = 5 := by
  let A := polyGrading k 6
  let p := projToSpecCoeff k 6
  let T := twistingSheaf A
  have products : quadraticSectionSpan (j ≫ p) H ⊤ = ⊤ := by
    rw [show j ≫ p = s from structureTriangle]
    exact degreeFive_quadratic_sections s hd H hH ample sq degree primitive
  have tensor := surjective_tensorSquare_restriction p j (T 1) H e complete products
  have r := degreeFiveRestrictionSurjectiveOfIso j (twistTensorIsoTwist A
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 7) k) 1 1 2 (by decide)) tensor
  have onto : Function.Surjective (degreeFiveFormRestriction j 2) := by
    intro z
    obtain ⟨F,eq⟩ := (r.comp (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection (A := k) 6 2).2) z
    exact ⟨F,(degreeFiveFormRestriction_apply j 2 F).trans eq⟩
  have source : Module.finrank k (polyGrading k 6 2) = 28 := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 7) k 2) = 28
    rw [MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    decide
  letI : Module.Finite k (polyGrading k 6 2) := Module.finite_of_finrank_pos (R := k) (by omega)
  have target : Module.finrank k (globalSectionsOverField k (j ≫ p) (degreeFiveTwist j 2)) = 23 := by
    rw [show j ≫ p = s from structureTriangle]
    have dims := (indexTwoHilbertStatement_proved k X s hd H ample sq).2.2.2
    rw [degree] at dims
    have eq : Module.finrank k (globalSectionsOverField k s (degreeFiveTwist j 2)) =
        Module.finrank k (globalSectionsOverField k s (Stacks.Ample.tensorPowModule X H 2)) := by
      rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
      exact finrank_cohomologyOverField_eq_of_iso k s (polynomialPullbackTwistPower j H e 2) 0
    omega
  let f := degreeFiveFormRestriction j 2
  have ranks := f.finrank_range_add_finrank_ker
  rw [show LinearMap.range f = ⊤ from LinearMap.range_eq_top.mpr onto, finrank_top] at ranks
  have total : 23 + Module.finrank k (LinearMap.ker f) = 28 := by
    calc
      _ = Module.finrank k (globalSectionsOverField k (j ≫ p) (degreeFiveTwist j 2)) +
          Module.finrank k (LinearMap.ker f) :=
        congrArg (fun n : ℕ => n + Module.finrank k (LinearMap.ker f)) target.symm
      _ = Module.finrank k (polyGrading k 6 2) := ranks
      _ = 28 := source
  exact ⟨onto, Nat.add_left_cancel (show 23 + Module.finrank k (LinearMap.ker f) = 23 + 5 from total)⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory Limits
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.ProjectiveSpace.Cohomology
universe u
namespace FanoThreefolds.PanelB

private theorem degreeFive_ambient_twist_vanishing (k : Type u) [Field k] (q : ℕ)
    (positive : 0 < q) (bound : q ≤ 6) :
    IsZero (projectiveH k 6 (twistOver 6 (Spec (.of k)) (3 - q : ℤ)) q) := by
  apply (isZero_cohomologyOverField_iff_isZero_hgroup k (projectiveSpaceToBase k 6) _ q).2
  apply Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing.isZero_Hgroup_twistOver_specOf_of_isZero
  by_cases neg : (3 - q : ℤ) < 0
  · exact isZero_twistCohomology_of_neg_le k 6 _ (by omega) neg q
  · exact isZero_twistCohomology k 6 _ q (by omega)

private theorem exact_twisted_ideal_sequence {Y : Scheme.{u}} (D : Y.IdealSheafData)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] :
    let unit := (Scheme.Modules.pullbackPushforwardAdjunction D.subschemeι).unit.app L
    ∃ (a : Stacks.RelativeVeryAmple.tensorModules Y (Stacks.Divisors.idealSheafOfModules D) L ⟶ L)
      (w : a ≫ unit = 0), (ShortComplex.mk a unit w).ShortExact := by
  intro unit
  obtain ⟨w, seq⟩ := Stacks.Divisors.exists_shortExact_invertibleTwist D L
    (recognitionDivisorInvertible Y L)
  exact ⟨_, w, seq⟩

private theorem coherent_closed_ideal {Y : Scheme.{u}} [noeth : IsLocallyNoetherian Y]
    (D : Y.IdealSheafData) : (Stacks.Divisors.idealSheafOfModules D).IsCoherent := by
  let i := D.subschemeι
  let A : Y.Modules := _root_.SheafOfModules.unit Y.ringCatSheaf
  let B : Y.Modules := (Scheme.Modules.pushforward i).obj (_root_.SheafOfModules.unit D.subscheme.ringCatSheaf)
  let g : A ⟶ B := AlgebraicGeometry.ClosedImmersionCoherentImage.unitToPushforwardUnit i
  have ca : A.IsCoherent := Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Y
  have cb : B.IsCoherent := AlgebraicGeometry.ClosedImmersionCoherentImage.isCoherent_pushforward_unit D.subschemeι
  exact @AlgebraicGeometry.isCoherent_kernel Y noeth A B ca cb g

/-- For a closed subscheme of P⁶, surjective quadratic restriction and the
2-regular vanishing on the subscheme make its actual ideal sheaf 3-regular.
Surjectivity of all higher restrictions follows by regularity propagation. -/
theorem degreeFive_idealRegular_and_higherRestriction {k : Type u} [Field k]
    (D : (projectiveSpaceOverRing 6 (.of k)).IdealSheafData)
    (quad : Function.Surjective (pullbackSectionTop D.subschemeι (twistOver 6 (Spec (.of k)) 2)))
    (van : ∀ q : ℕ, 1 ≤ q → q ≤ 5 →
      IsZero (cohomologyOverField k (D.subschemeι ≫ projectiveSpaceToBase k 6)
        ((Scheme.Modules.pullback D.subschemeι).obj (twistOver 6 (Spec (.of k)) (2 - q : ℤ))) q)) :
    let I := Stacks.Divisors.idealSheafOfModules D
    (∃ coh : I.IsCoherent, @IsMRegular k _ 6 I coh 3) ∧
      ∀ d : ℤ, 2 ≤ d → Function.Surjective (pullbackSectionTop D.subschemeι (twistOver 6 (Spec (.of k)) d)) := by
  intro I
  let S := Spec (.of k)
  let Y := projectiveSpaceOverRing 6 (.of k)
  let p := projectiveSpaceToBase k 6
  let i := D.subschemeι
  let L := twistOver 6 S
  letI : IsLocallyNoetherian (projectiveSpaceOverRing 6 (.of k)) :=
    projectiveSpaceOver_isLocallyNoetherian 6 (Spec (.of k))
  letI hI : I.IsCoherent := coherent_closed_ideal D
  letI (d : ℤ) : Stacks.Ample.IsInvertibleModule Y (L d) :=
    Stacks.AlgebraicGeometry.ProjTwistTensorPow.isInvertibleModule_twistOver 6 S d
  have reg : @IsMRegular k _ 6 I hI 3 := by
    intro q hq bound
    cases q with
    | zero => omega
    | succ t =>
      let d : ℤ := 3 - (t + 1 : ℕ)
      let G := (Scheme.Modules.pullback i).obj (L d)
      let u := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (L d)
      obtain ⟨a, w, seq⟩ := exact_twisted_ideal_sequence D (L d)
      obtain ⟨δ, _, _, atδ, afterδ⟩ := exists_cohomologyOverField_longExactSequence k p seq
      have zeroδ (z : cohomologyOverField k p ((Scheme.Modules.pushforward i).obj G) t) : δ t z = 0 := by
        by_cases eq : t = 0
        · subst t
          have onto : Function.Surjective (cohomologyOverFieldMap k p u 0) :=
            (surjective_cohomologyOverFieldMap_zero_iff k p u).2 quad
          exact (atδ 0 z).2 (onto z)
        · have v : IsZero (cohomologyOverField k (i ≫ p) G t) := by
            have dEq : d = 2 - t := by dsimp only [d]; push_cast; ring
            dsimp only [G]
            rw [dEq]
            exact van t (by omega) (by omega)
          letI := ModuleCat.subsingleton_of_isZero
            (v.of_iso (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i p G t).symm)
          exact (congrArg (δ t) (Subsingleton.elim z 0)).trans (map_zero _)
      apply (isZero_cohomologyOverField_iff_isZero_hgroup k p (projectiveTwist 6 I d) (t+1)).1
      apply ModuleCat.isZero_iff_subsingleton.mpr
      apply (subsingleton_iff_forall_eq 0).2
      intro x
      letI := ModuleCat.subsingleton_of_isZero (degreeFive_ambient_twist_vanishing k (t+1) (by omega) bound)
      obtain ⟨z, hz⟩ := (afterδ t x).1 (Subsingleton.elim _ _)
      exact hz.symm.trans (zeroδ z)
  refine ⟨⟨hI, reg⟩, fun d hd => ?_⟩
  have reg' : @IsMRegular k _ 6 I hI (d+1) :=
    Int.leInduction (m := (3 : ℤ)) (motive := fun j _ => @IsMRegular k _ 6 I hI j)
      reg (fun j _ h => @isMRegular_add_one k _ 6 I hI j h) (d+1) (by omega)
  have vh := reg' 1 (by decide) (by decide)
  have cancel : d + 1 - (1 : ℕ) = d := by push_cast; ring
  rw [cancel] at vh
  letI := ModuleCat.subsingleton_of_isZero
    ((isZero_cohomologyOverField_iff_isZero_hgroup k p (projectiveTwist 6 I d) 1).2 vh)
  let u := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (L d)
  obtain ⟨a,w,seq⟩ := exact_twisted_ideal_sequence D (L d)
  obtain ⟨_, _, _, atδ, _⟩ := exists_cohomologyOverField_longExactSequence k p seq
  apply (surjective_cohomologyOverFieldMap_zero_iff k p u).1
  exact fun y => (atδ 0 y).1 (Subsingleton.elim _ _)

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.Ample (tensorPowModule)

universe u
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
@[instance_reducible] noncomputable local instance pfaffianNormalMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

private theorem sectionTop_iso_bijective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (M : Y.Modules) : Function.Bijective (pullbackSectionTop f M) := by
  let u := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  letI : IsIso u := Stacks.AlgebraicGeometry.RelativeProjChain.isIso_pullbackPushforwardAdjunction_unit_app f M
  let e := asIso u
  exact ⟨Scheme.Modules.hom_app_injective e (op ⊤),
    fun y => ⟨e.inv.app ⊤ y, Scheme.Modules.app_inv_app e.symm ⊤ y⟩⟩

private theorem surjective_sectionTop_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) :
    Function.Surjective (pullbackSectionTop (f ≫ g) M) ↔
      Function.Surjective ((pullbackSectionTop f ((Scheme.Modules.pullback g).obj M)) ∘
        (pullbackSectionTop g M)) := by
  let e := (Scheme.Modules.pullbackComp f g).app M
  constructor
  · intro sur y
    obtain ⟨x, hx⟩ := sur (e.hom.app ⊤ y)
    exact ⟨x, (pullbackSectionTop_comp f g M x).symm.trans
      ((congrArg (e.inv.app ⊤) hx).trans (Scheme.Modules.app_inv_app e ⊤ y))⟩
  · intro sur y
    obtain ⟨x, hx⟩ := sur (e.inv.app ⊤ y)
    exact ⟨x, Scheme.Modules.inv_app_injective e (op ⊤) ((pullbackSectionTop_comp f g M x).trans hx)⟩

private theorem degreeFive_subscheme_restriction {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (e : degreeFiveTwist j 1 ≅ H)
    (quadratic : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 2))) :
    ∀ d : ℤ, 2 ≤ d → Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) d)) := by
  let m := Stacks.ProjectiveCohomology.projModelIso k 6
  let g := j ≫ m.hom
  letI : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (j ≫ m.hom))
  let D := g.ker
  let i := D.subschemeι
  let b := g.toImage
  letI : IsIso b := inferInstanceAs (IsIso g.toImage)
  let L := twistOver 6 (Spec (.of k))
  let T := twistingSheaf (polyGrading k 6)
  have fac : b ≫ i = g := g.toImage_imageι
  let c (d : ℤ) : (Scheme.Modules.pullback m.hom).obj (L d) ≅ T d :=
    Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 6 d
  let modules (d : ℤ) :
      (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback i).obj (L d)) ≅ degreeFiveTwist j d :=
    (Scheme.Modules.pullbackComp b i).app _ ≪≫ (Scheme.Modules.pullbackCongr fac).app _ ≪≫
      ((Scheme.Modules.pullbackComp j m.hom).app _).symm ≪≫ (Scheme.Modules.pullback j).mapIso (c d)
  have same (d : ℤ) :
      Function.Surjective (pullbackSectionTop i (L d)) ↔ Function.Surjective (pullbackSectionTop j (T d)) := by
    let F := pullbackSectionTop b ((Scheme.Modules.pullback i).obj (L d))
    let G := pullbackSectionTop i (L d)
    let V := pullbackSectionTop j ((Scheme.Modules.pullback m.hom).obj (L d))
    let W := pullbackSectionTop m.hom (L d)
    have fb := sectionTop_iso_bijective b ((Scheme.Modules.pullback i).obj (L d))
    have wb := sectionTop_iso_bijective m.hom (L d)
    have maps :
        Function.Surjective (F ∘ G) ↔ Function.Surjective (V ∘ W) := by
      exact (surjective_sectionTop_comp b i (L d)).symm.trans
        ((congrArg (fun t => Function.Surjective (pullbackSectionTop t (L d))) fac).to_iff.trans
          (surjective_sectionTop_comp j m.hom (L d)))
    constructor
    · intro h
      have r := maps.1 (fb.2.comp h)
      exact degreeFiveRestrictionSurjectiveOfIso j (c d)
        (fun y => by obtain ⟨x,hx⟩ := r y; exact ⟨W x,hx⟩)
    · intro h y
      have ht := degreeFiveRestrictionSurjectiveOfIso j (c d).symm h
      obtain ⟨x, hx⟩ := maps.2 (ht.comp wb.2) (F y)
      exact ⟨x, fb.1 hx⟩
  have van (q : ℕ) (hq : 1 ≤ q) (_ : q ≤ 5) :
      IsZero (cohomologyOverField k (i ≫ projectiveSpaceToBase k 6)
        ((Scheme.Modules.pullback i).obj (L (2-q : ℤ))) q) := by
    let d : ℤ := 2-q
    let target := (Scheme.Modules.pullback i).obj (L d)
    let cmp := modules d ≪≫ polynomialPullbackTwistPower j H e d
    have hv := (isZero_cohomologyOverField_iff_isZero_hgroup k s (tensorPowModule X H d) q).1
      (ModuleCat.isZero_iff_subsingleton.mpr (indexTwo_regularVanishing s hd H ample sq 2 (by decide) q hq))
    have hX : IsZero (Hgroup X.ringCatSheaf ⊤ q ((Scheme.Modules.pullback b).obj target)) :=
      hv.of_iso ((Hfunctor X.ringCatSheaf ⊤ q).mapIso cmp)
    exact (isZero_cohomologyOverField_iff_isZero_hgroup k (i ≫ projectiveSpaceToBase k 6) target q).2
      ((Stacks.Cohomology.SchemeIso.isZero_Hgroup_pullback_iff (asIso b) target q).1 hX)
  have higher := (degreeFive_idealRegular_and_higherRestriction D ((same 2).2 quadratic) van).2
  exact fun d hd => (same d).1 (higher d hd)

private theorem scalar_sections_surjective {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X] (p : Y ⟶ Spec (.of k))
    (j : X ⟶ Y) (structureTriangle : j ≫ p = s) :
    Function.Surjective (pullbackSectionTop j (Scheme.unitModule Y)) := by
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop) :=
    isIso_globalSections_of_finrank_eq_one s (finrank_globalSections_eq_one k s)
  let e := Scheme.Modules.pullbackUnitIso j
  intro y
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop)).2
    (e.hom.app ⊤ y)
  exact ⟨baseRingMap p a, Scheme.Modules.hom_app_injective e (op ⊤)
    ((pullbackUnitIso_pullbackSectionTop j (baseRingMap p a)).trans
      ((baseRingMap_comp s p j structureTriangle a).trans ha))⟩

/-- Projective normal generation in every nonnegative degree for the actual
seven-variable polynomial embedding. The restriction is the geometric
pullback, including constants. -/
theorem degreeFive_all_forms_restrict {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (degree : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5)
    (primitive : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H hH)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6 = s) (e : degreeFiveTwist j 1 ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1)))
    (d : ℕ) : Function.Surjective (degreeFiveFormRestriction j d) := by
  let A := polyGrading k 6
  let P := AlgebraicGeometry.Proj A
  let T := twistingSheaf A
  have quad := (degreeFive_quadratic_equation_kernel s hd H hH ample sq degree primitive j structureTriangle e linear).1
  have degreeTwo : Function.Surjective (pullbackSectionTop j (T 2)) := by
    intro y
    obtain ⟨a, ha⟩ := quad y
    exact ⟨AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection A 2 a,
      (degreeFiveFormRestriction_apply j 2 a).symm.trans ha⟩
  have res : Function.Surjective (pullbackSectionTop j (T (d : ℤ))) := by
    rcases d with _ | n
    · letI : Stacks.Ample.IsInvertibleModule P (T 1) :=
        Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf A
          (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) 1
      let c := (Stacks.Ample.tensorPowModuleZeroIso P (T 1)).symm ≪≫
        Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf A
          (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 7) k) 0
      exact degreeFiveRestrictionSurjectiveOfIso j c (scalar_sections_surjective s (projToSpecCoeff k 6) j structureTriangle)
    · rcases n with _ | n
      · exact linear
      · exact degreeFive_subscheme_restriction s hd H ample sq j e degreeTwo _ (by omega)
  intro y
  obtain ⟨a,ha⟩ := (res.comp (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection (A := k) 6 d).2) y
  exact ⟨a,(degreeFiveFormRestriction_apply j d a).trans ha⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
@[instance_reducible] noncomputable local instance intrinsicCoordinateMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Actual degree-n polynomials modulo all genuine homogeneous equations of j. -/
noncomputable def embeddedCoordinatePiece {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j] (n : ℕ) :
    Submodule k (MvPolynomial (Fin 7) k ⧸ idealOfClosedSubscheme (polyGrading k 6) j) :=
  LinearMap.range ((Ideal.Quotient.mkₐ k (idealOfClosedSubscheme (polyGrading k 6) j)).toLinearMap.comp
    (polyGrading k 6 n).subtype)

theorem formRestriction_zero_iff_mem_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j] (n : ℕ)
    (x : polyGrading k 6 n) :
    degreeFiveFormRestriction j n x=0 ↔ x.val ∈ idealOfClosedSubscheme (polyGrading k 6) j := by
  let A := polyGrading k 6
  let L : (AlgebraicGeometry.Proj A).Modules := twistingSheaf A (n : ℤ)
  let v : Γ(L, ⊤) := degreeSection A n x
  have topEq : degreeFiveFormRestriction j n x = pullbackSectionTop j L v :=
    degreeFiveFormRestriction_apply j n x
  have globalEq := pullbackGlobalSections_eq_pullbackSectionTop j L v
  constructor
  · intro h
    exact mem_idealOfClosedSubscheme A j n x (globalEq.trans (topEq.symm.trans h))
  · intro h
    have hx := (mem_idealOfClosedSubscheme_iff A j x.val).mp h n
    have component : DirectSum.decompose A x.val n = x := Subtype.ext (DirectSum.decompose_of_mem_same A x.property)
    have atForm := congrArg (fun b : A n => pullbackGlobalSections j L (degreeSection A n b)) component
    exact topEq.trans (globalEq.symm.trans (atForm.symm.trans hx))

/-- The original closed image's homogeneous coordinate ring and its section
space agree componentwise as vector spaces whenever the indicated geometric
restriction is onto. The isomorphism is induced by restricting polynomials. -/
noncomputable def embeddedCoordinateSectionsEquiv {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j] (n : ℕ)
    (onto : Function.Surjective (degreeFiveFormRestriction j n)) :
    embeddedCoordinatePiece j n ≃ₗ[k] globalSectionsOverField k (j ≫ projToSpecCoeff k 6)
      (degreeFiveTwist j n) := by
  let I := idealOfClosedSubscheme (polyGrading k 6) j
  let F := degreeFiveFormRestriction j n
  let Q := (Ideal.Quotient.mkₐ k I).toLinearMap.comp (polyGrading k 6 n).subtype
  have ker : LinearMap.ker Q = LinearMap.ker F := by
    ext z
    change Ideal.Quotient.mk I z.val=0 ↔ F z=0
    exact Ideal.Quotient.eq_zero_iff_mem.trans (formRestriction_zero_iff_mem_ideal j n z).symm
  exact Q.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ ker).trans
    (F.quotKerEquivOfSurjective onto))

/-- The Hilbert function of the actual saturated homogeneous coordinate ring
of the complete model, in every nonnegative degree. -/
theorem degreeFive_coordinate_hilbert {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X=3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (deg : selfIntersectionNumber k s (𝟙 X) 3 hd.le H=5)
    (primitive : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H hH)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6=s) (e : degreeFiveTwist j 1 ≅ H)
    (complete : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) (n : ℕ) :
    6*(Module.finrank k (embeddedCoordinatePiece j n) : ℤ) =
      5*(n:ℤ)*(n+1)*(n+2)+6*(n+1) := by
  let c := embeddedCoordinateSectionsEquiv j n
    (degreeFive_all_forms_restrict s hd H hH ample sq deg primitive j structureTriangle e complete n)
  rw [c.finrank_eq,structureTriangle,finrank_globalSectionsOverField,
    finrank_cohomologyOverField_eq_of_iso k s (polynomialPullbackTwistPower j H e n) 0,
    ← finrank_globalSectionsOverField]
  simpa only [deg] using indexTwoHilbertFunction s hd H ample sq n

end FanoThreefolds.PanelB
end
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible FanoThreefolds.recognitionTwistsMonoidal

/-- In the complete embedding of the supplied primitive degree-five threefold,
every section of every nonnegative twist is the restriction of a homogeneous form of
that degree over the original field. -/
theorem primitive_degreeFive_projectively_normal_embedding
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (line : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (root : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (degree : selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 5)
    (generator : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H line))) :
    ∃ f : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6), IsClosedImmersion f ∧
      f ≫ projToSpecCoeff k 6 = s ∧ Nonempty (degreeFiveTwist f 1 ≅ H) ∧
      Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading k 6) 1)) ∧
      ∀ (n : ℕ) (z : Γ(degreeFiveTwist f n, ⊤)), ∃ F : polyGrading k 6 n,
        pullbackSectionTop f (twistingSheaf (polyGrading k 6) n) (degreeSection (polyGrading k 6) n F) = z := by
  obtain ⟨f, closed, triangle, ⟨polarization⟩, complete⟩ :=
    degreeFiveCompleteEmbeddingStatement_proved k X s dim H line ample root degree generator
  letI : IsClosedImmersion f := closed
  refine ⟨f, closed, triangle, ⟨polarization⟩, complete, ?_⟩
  intro n z
  obtain ⟨F, hF⟩ := degreeFive_all_forms_restrict s dim H line ample root degree generator.2
    f triangle polarization complete.2 n z
  exact ⟨F, (degreeFiveFormRestriction_apply f n F).symm.trans hF⟩

end FanoThreefolds.PanelB
end

