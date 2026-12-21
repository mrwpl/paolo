import FanoThreefolds.PanelEGenusThreeImage
import FanoThreefolds.LowGenusImagePrimes
import FanoThreefolds.NativeGenusBoundGeneratedMap

/-! The height-one calculation on the tangent image must retain its
homogeneous ideal, so that cubic relations can be tested on one chart. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
  (degreeSection degreeSection_zero twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (idealOfClosedSubscheme mem_idealOfClosedSubscheme)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition
open LowGenus MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem image_equation [IsIntegral X]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (hd : topologicalKrullDim X = 3) :
    ∃ (d : ℕ) (F : polyGrading k 4 d),
      (F : MvPolynomial (Fin 5) k) ≠ 0 ∧ j.ker = fourSpaceEquationIdeal F ∧
      idealOfClosedSubscheme (polyGrading k 4) j = Ideal.span {F.val} := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let G := polyGrading k 4
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 4)
  letI : IsLocallyNoetherian X := isLocallyNoetherian_of_isClosedImmersion j
  have hdW (W : Set X) (hW : W ∈ irreducibleComponents X) : topologicalKrullDim W = 3 := by
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hW
    subst W
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph).trans hd
  obtain ⟨d, f, hf, hgen⟩ :=
    ProjectiveSpectrum.Proj.projectiveSpace_exists_homogeneous_eq_idealOfClosedSubscheme_of_codimension_one
      k 4 j (PlaneConic.hasNoEmbeddedPoints_of_isIntegral X) fun W hW _ hx =>
        ProjectiveSpectrum.Proj.projectiveSpace_codimension_closureSingleton_eq_one k 4 j hx
          (by rw [hdW W hW]; rfl)
  let F : G d := ⟨f, hf⟩
  have eqn : j.ker = fourSpaceEquationIdeal F :=
    ProjectiveSpectrum.Proj.projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span
      k 5 j F hgen
  refine ⟨d, F, ?_, eqn, hgen⟩
  intro hzero
  have hF : F = 0 := Subtype.ext hzero
  letI : Stacks.Ample.IsInvertibleModule P (twistingSheaf G (d : ℤ)) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf G
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) (d : ℤ)
  letI : Stacks.SheafOfModules.IsInvertible P.presheaf P.ringCatIsSheaf (twistingSheaf G (d : ℤ)) :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  haveI : IsIso j := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr <| by
    change j.ker = ⊥
    rw [eqn, hF, fourSpaceEquationIdeal, degreeSection_zero]
    exact AlgebraicGeometry.zeroScheme_zero (X := P) (twistingSheaf G (d : ℤ) : P.Modules)
  have eqdim := IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph j).isHomeomorph
  rw [hd, Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 5) (by decide)] at eqdim
  norm_num at eqdim

private theorem cubic_ideal [IsIntegral X]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (a : polyGrading k 4 3) (h : a.val ∈ (j (genericPoint X)).asHomogeneousIdeal) :
    a.val ∈ idealOfClosedSubscheme (polyGrading k 4) j := by
  classical
  let L := PanelG.RegularCut.cutTwist j 3
  let t : Γ(L, ⊤) := restrictForms j 3 a
  letI inv : Stacks.Ample.IsInvertibleModule X L := PanelG.RegularCut.cutTwistInvertible j 3
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    recognitionDivisorInvertible X L
  have z : t = 0 := by
    by_contra nz
    obtain ⟨x,hx⟩ := nonempty_nonvanishingLocus_of_ne_zero L t nz
    have hx' : x ∈ Stacks.Ample.nonvanishingLocus L t :=
      (Set.ext_iff.mp (nonvanishingLocus_sectionsOfTop_eq L t) x).1 hx
    let U := j ⁻¹ᵁ Proj.basicOpen (polyGrading k 4) a.val
    have xU : x ∈ U := (nonvanishing_restrictForms_iff j 3 a x).1 hx'
    have ηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open U.isOpen xU
    exact ηU h
  let A := polyGrading k 4
  let T : (AlgebraicGeometry.Proj A).Modules := twistingSheaf A (3 : ℤ)
  let w : Γ(T, ⊤) := degreeSection A 3 a
  have eq : t = pullbackSectionTop j T w := rfl
  exact mem_idealOfClosedSubscheme A j 3 a
    ((pullbackGlobalSections_eq_pullbackSectionTop j T w).trans (eq.symm.trans z))

private theorem small_degrees (e d : ℕ) (h : (e:ℤ) * (d:ℤ) = 4) :
    d = 1 ∨ d = 2 ∨ d = 4 := by
  have ne : e ≠ 0 := by
    intro hz
    rw [hz,Nat.cast_zero,zero_mul] at h
    norm_num at h
  have upper : (d:ℤ) ≤ 4 :=
    (le_mul_of_one_le_left (by omega : (0:ℤ) ≤ (d:ℤ)) (by omega : (1:ℤ) ≤ (e:ℤ))).trans_eq h
  by_cases hd : d = 0
  · rw [hd,Nat.cast_zero,mul_zero] at h
    norm_num at h
  by_cases hd' : d = 3
  · rw [hd'] at h
    omega
  omega

theorem cubic_clear [IsIntegral X]
    (i : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion i]
    (dy : topologicalKrullDim X = 3) (e : ℕ)
    (cube : (e:ℤ) * selfIntersectionNumber k (i ≫ projToSpecCoeff k 4) (𝟙 _) 3 dy.le
      (PanelG.RegularCut.cutTwist i 1) = 4)
    (no_quad : ∀ Q : polyGrading k 4 2, Q.val ∈ (i (genericPoint X)).asHomogeneousIdeal →
      Q.val = 0) :
    ∀ F : polyGrading k 4 3, F.val ∈ (i (genericPoint X)).asHomogeneousIdeal → F.val = 0 := by
  obtain ⟨d,G,nz,ker,principal⟩ := image_equation i dy
  obtain ⟨iso,tri⟩ := presentation_of_kernel i (fourSpaceEquationIdeal G) ker
  let j := (fourSpaceEquationIdeal G).subschemeι
  have dim := (IsHomeomorph.topologicalKrullDim_eq _ iso.hom.homeomorph.isHomeomorph).symm.trans dy
  letI : Stacks.Ample.IsInvertibleModule _ (restrictedTwist j 1) := doubleQuadricTwistInvertible j 1
  letI : Stacks.Ample.IsInvertibleModule _ (restrictedTwist i 1) := doubleQuadricTwistInvertible i 1
  have eqm := (hyperplaneCubeOverIso iso j i tri dy dim).trans (equation_hyperplaneCube G nz dim)
  have prod : (e:ℤ) * (d:ℤ) = 4 := (congrArg ((e:ℤ) * ·) eqm).symm.trans cube
  rcases small_degrees e d prod with rfl | rfl | rfl
  · have mem := mem_imagePrime_of_equation i 1 G (by rw [ker] <;> exact le_rfl) (genericPoint X)
    let Q : polyGrading k 4 2 := ⟨G.val * MvPolynomial.X 0,G.property.mul (isHomogeneous_X k 0)⟩
    have mq : Q.val ∈ (i (genericPoint X)).asHomogeneousIdeal :=
      Ideal.mul_mem_right (MvPolynomial.X (0 : Fin 5)) (i (genericPoint X)).asHomogeneousIdeal.toIdeal mem
    have ne : (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) k) ≠ 0 := by
      intro h
      have z := congrArg (aeval (fun _ : Fin 5 => (1:k)) : MvPolynomial (Fin 5) k →ₐ[k] k) h
      rw [aeval_X,map_zero] at z
      exact one_ne_zero z
    exact (mul_ne_zero nz ne (no_quad Q mq)).elim
  · exact (nz (no_quad G (mem_imagePrime_of_equation i 2 G (by rw [ker] <;> exact le_rfl)
      (genericPoint X)))).elim
  · intro F h
    have mem := cubic_ideal i F h
    rw [principal,Ideal.mem_span_singleton] at mem
    obtain ⟨p,hp⟩ := mem
    by_contra nf
    have np : p ≠ 0 := fun z => nf (by rw [hp,z,mul_zero])
    have deg := congrArg MvPolynomial.totalDegree hp
    rw [MvPolynomial.IsHomogeneous.totalDegree F.property nf,totalDegree_mul_of_isDomain nz np,
      MvPolynomial.IsHomogeneous.totalDegree G.property nz] at deg
    omega

end FanoThreefolds.PanelE.GenusSevenRecognition
