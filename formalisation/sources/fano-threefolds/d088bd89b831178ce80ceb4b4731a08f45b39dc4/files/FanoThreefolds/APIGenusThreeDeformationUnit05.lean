import FanoThreefolds.APIGenusThreeDeformationUnit04
import FanoThreefolds.APIGenusThreeDeformationUnit01
import FanoThreefolds.APIGenusThreeDeformationUnit09
import FanoThreefolds.APILowGenusRingsUnit08
import FanoThreefolds.PanelEDoubleQuadricGeometry

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.API20261208
open API20261207
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra recognitionDivisorInvertible
  cutBaseInvertible cutTwistInvertible doubleQuadricTwistInvertible
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso Stacks.SheafInternalHom.isLocalization_sheafify
  Stacks.SheafInternalHom.monoidalCategory Stacks.SheafInternalHom.sheafifyMonoidal
  Stacks.SheafInternalHom.braidedCategory Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.sectionAlgebra
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem singleton_regular {k : Type u} [Field k] {N d : ℕ}
    (f : polyGrading k N d) (nz : f.val ≠ 0) (hd : 0 < d) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k) [f.val] := by
  let R := MvPolynomial (Fin (N+1)) k
  refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff R _).2 (fun _ _ h => mul_left_cancel₀ nz h), ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_singleton]
  apply Ne.symm
  apply ne_top_of_le_ne_top (RingHom.ker_ne_top (MvPolynomial.constantCoeff : R →+* k))
  apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  change f.val.coeff 0 = 0
  exact f.property.coeff_eq_zero (by simpa using hd.ne)

/-- The two defining equations deform the supplied double quadric over its original field. -/
theorem doubleQuadric_pencil_at_zero {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (volume : LowGenus.AtVolume s dim 4)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (complete : LowGenus.CompletePolarization s j)
    (double : LowGenus.DoubleQuadricImage j) :
    ∃ (Q : polyGrading k 4 2) (G : polyGrading k 4 4), Q.val ≠ 0 ∧
      (∀ a : k, Q.val ^ 2 - a ^ 2 • G.val ≠ 0) ∧
      ∃ m : X ⟶ (coverPair Q G).pencil.model,
        IsPullback m s (coverPair Q G).pencil.toSpec (parameterValue 0) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsProper s := isProper_of_isProjectiveMorphism s (inferInstance : IsProjectiveVariety k s).isProjective
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  obtain ⟨Q,nq,kerQ,_,intX,intQ,π,fin,dom,tri,onto,_,flat,b,_,_,alg,_⟩ := double
  obtain ⟨base,⟨pol⟩,_⟩ := complete
  subst s
  let i := j.ker.subschemeι
  let p := projToSpecCoeff k 4
  letI : IsIntegral j.ker.subscheme := intQ
  letI : IsFinite π := fin
  letI : Flat π := flat
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  letI : X.Over (Spec (.of k)) := ⟨j ≫ p⟩
  letI : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper (j ≫ projToSpecCoeff k 4))
  let d := fun _ : Fin 1 => 2
  let qs : ∀ a, polyGrading k 4 (d a) := fun _ => Q
  have ker : i.ker = ⨆ a, equationIdeal (qs a) := by
    change i.ker = ⨆ _ : Fin 1, equationIdeal Q
    rw [iSup_const]
    exact j.ker.ker_subschemeι.trans kerQ
  let t := projectiveCutTower d qs i (singleton_regular Q nq (by decide)) ker
  have rank (n : ℕ) : Module.finrank k (globalSectionsOverField k (j ≫ p) (cutTwist j n)) =
      Module.finrank k (globalSectionsOverField k (i ≫ p) (cutTwist i n)) +
      Module.finrank k (globalSectionsOverField k (i ≫ p) (cutTwist i ((n:ℤ)-2))) := by
    let T := ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 4) (n:ℤ)
    let e : cutTwist j n ≅ doubleQuadricTwist i π n :=
      (Scheme.Modules.pullbackCongr tri.symm).app T ≪≫ ((Scheme.Modules.pullbackComp π i).app T).symm
    have coeff : j ≫ p = π ≫ i ≫ p := by rw [← Category.assoc,tri]
    letI (r : ℤ) : (restrictedTwist i r).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) _
    letI (r : ℤ) := finiteDimensional_cohomologyOverField_of_isProper k (i ≫ p) (restrictedTwist i r) 0
    obtain ⟨split⟩ := doubleQuadricCohomology i π b alg (i ≫ p) n 0
    simp only [finrank_globalSectionsOverField]
    rw [finrank_cohomologyOverField_eq_of_iso k (j ≫ p) e 0,coeff]
    exact split.finrank_eq.trans Module.finrank_prod
  obtain ⟨φ,z,G,graded,baseKer,sq,ind,span⟩ := doubleCoverCoordinates (w := 2) π onto j i tri
    j.ker.ker_subschemeι.symm t (by change 1 < 4; decide)
    (ker.trans (formsIdeal_ofFn d qs).symm) _ pol (by decide) rank
  let g := coverMap φ z.val
  have gen_onto : (∀ i : Fin 6, g (MvPolynomial.X i) ∈ AlgebraicGeometry.GenusOne.gradingK A k (coverWeights i)) ∧ Function.Surjective g := by
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · change coverMap φ z.val (MvPolynomial.X (Fin.last 5)) ∈ AlgebraicGeometry.GenusOne.gradingK A k 2
        rw [coverMap_last]
        exact z.property
      · simp only [coverWeights, Fin.val_castSucc, if_neg a.isLt.ne]
        change coverMap φ z.val _ ∈ _
        rw [← MvPolynomial.rename_X Fin.castSucc a, coverMap_base]
        exact graded a
    · intro x
      change x ∈ g.range
      rw [← DirectSum.sum_support_decompose (AlgebraicGeometry.GenusOne.gradingK A k) x]
      apply g.range.sum_mem
      intro d _
      obtain ⟨a,b,h⟩ := span d (DirectSum.decompose (AlgebraicGeometry.GenusOne.gradingK A k) x d)
      refine ⟨rename Fin.castSucc a + MvPolynomial.X (Fin.last 5) * rename Fin.castSucc b, ?_⟩
      change coverMap φ z.val (_ + _ * _) = _
      rw [map_add, map_mul, coverMap_last, coverMap_base, coverMap_base]
      exact h.symm
  have base : RingHom.ker φ.toRingHom = Ideal.span {Q.val} := by simpa [formList,qs] using baseKer
  have kerG : RingHom.ker g.toRingHom = (coverPair Q G).ideal.toIdeal := by
    change RingHom.ker (coverMap φ z.val).toRingHom = Ideal.span {rename Fin.castSucc Q.val, coverEquation G.val}
    rw [coverMap_kernel φ z.val G.val sq ind, base, Ideal.map_span, Set.image_singleton]
    exact (Ideal.span_insert (rename Fin.castSucc Q.val) {coverEquation G.val}).symm
  have qvan : φ Q.val = 0 := by
    change Q.val ∈ RingHom.ker φ.toRingHom
    rw [base]; exact Ideal.mem_span_singleton_self _
  have oneNZ : φ 1 ≠ 0 := by
    intro bad
    have h : (1 : MvPolynomial (Fin 5) k) ∈ RingHom.ker φ.toRingHom := bad
    rw [base] at h
    have le : Ideal.span {Q.val} ≤ RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 5) k →+* k) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Q.property.coeff_eq_zero (d := 0) (by simp)))
    have no : MvPolynomial.constantCoeff (1 : MvPolynomial (Fin 5) k) = 0 := le h
    simpa using no
  letI : Nontrivial (Stacks.GradedSections.sectionRing A) := ⟨⟨_,_,oneNZ⟩⟩
  have nz : z ≠ 0 := by
    intro bad
    have absurd := ind 0 1 (by simp [bad])
    simpa using absurd
  have nzG : φ G.val ≠ 0 := by
    rw [← sq, pow_two]
    exact DegreeOneResume.NativeGradedRestriction.grade_mul_ne_zero A z z nz nz
  refine ⟨Q,G,nq,?_,pencil_special_fibre A ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).mp volume.1) (coverPair Q G) g gen_onto.2 kerG gen_onto.1⟩
  intro a eq
  by_cases ha : a = 0
  · exact pow_ne_zero 2 nq (by simpa [ha] using eq)
  · have bad := congrArg φ (sub_eq_zero.mp eq)
    rw [map_pow, qvan, zero_pow (by decide : 2 ≠ 0), map_smul] at bad
    apply nzG
    calc
      φ G.val = (a ^ 2)⁻¹ • (a ^ 2 • φ G.val) := by
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ha), one_smul]
      _ = 0 := by rw [← bad, smul_zero]

end
end FanoThreefolds.PanelE.API20261208
