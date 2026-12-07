import DelPezzo.CastelnuovoCubicSurface
import DelPezzo.CastelnuovoAnticanonicalSectionRank
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.TwistSectionTransport
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.IdealSheafOfHypersurface
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.TwistSectionsAreForms

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection idealOfClosedSubscheme)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli (projectiveSpaceCoordSection)
open Stacks.ProjectiveSpace.Cohomology

universe u

namespace DelPezzo

section Hypersurface

variable {k : Type u} [Field k]

/-- Restriction of forms of any nonnegative degree to a hypersurface in P³ is onto
on actual global sections: the kernel twist on P³ has vanishing H¹ in every degree. -/
theorem surjective_twist_restriction_hypersurface {X : Scheme.{u}}
    (j : X ⟶ Proj (polyGrading k 3)) [IsClosedImmersion j] (d : ℕ) (F : polyGrading k 3 d)
    (hn : (F : MvPolynomial (Fin 4) k) ≠ 0)
    (hid : idealOfClosedSubscheme (polyGrading k 3) j = Ideal.span {(F : MvPolynomial (Fin 4) k)}) (n : ℕ) :
    Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 3) (n : ℤ))) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 3)
  let p := projToSpecCoeff k 3
  let L : P.Modules := twistingSheaf (polyGrading k 3) (d : ℤ)
  let M : P.Modules := twistingSheaf (polyGrading k 3) ((n : ℤ) - d)
  let N : P.Modules := twistingSheaf (polyGrading k 3) (n : ℤ)
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 3) cov (d : ℤ)
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 3) cov ((n : ℤ) - d)
  let t := Stacks.PresheafOfModules.sectionOfTop L.val (degreeSection (polyGrading k 3) d F)
  have ht : t.eval (Opposite.op ⊤) = degreeSection (polyGrading k 3) d F := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  let Z := zeroScheme P L (t.eval (Opposite.op ⊤))
  have hz : j.ker = Z := by
    change j.ker = zeroScheme P L (t.eval (Opposite.op ⊤))
    rw [ht]
    exact ProjectiveSpectrum.Proj.projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span k 4 j F hid
  have hreg := isRegularSection_of_eval_top_ne_zero (X := P) L t
    (ht.symm ▸ degreeSection_ne_zero k 3 d F hn)
  obtain ⟨w, hse⟩ := shortExact_zeroScheme_twist_of_isRegularSection P L t hreg M
  have hv : Subsingleton (cohomologyOverField k p M 1) :=
    ModuleCat.subsingleton_of_isZero ((isZero_twistCohomology k 3 ((n : ℤ) - d) 1
      (by omega)).of_iso (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 3 M 1))
  have sur := (exact_global_sections_of_subsingleton_h1 p hse hv).1
  let β := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (polyGrading k 3) cov
    ((n : ℤ) - d) (d : ℤ) ≪≫ eqToIso (congrArg (twistingSheaf (polyGrading k 3)) (sub_add_cancel (n : ℤ) d))
  have hs : Function.Surjective (pullbackSectionTop Z.subschemeι N) := by
    intro y
    let ep := (Scheme.Modules.pullback Z.subschemeι).mapIso β
    obtain ⟨x, hx⟩ := sur (ep.inv.val.app (Opposite.op ⊤) y)
    refine ⟨β.hom.val.app (Opposite.op ⊤) x, (pullbackSectionTop_naturality Z.subschemeι β.hom x).symm.trans ?_⟩
    exact (congrArg (ep.hom.val.app (Opposite.op ⊤)) hx).trans (Scheme.Modules.hom_app_inv_app ep _ _)
  let g := IsClosedImmersion.lift Z.subschemeι j (by rw [Scheme.IdealSheafData.ker_subschemeι, hz])
  letI : IsIso g := IsClosedImmersion.isIso_lift _ _ (by rw [Scheme.IdealSheafData.ker_subschemeι, hz])
  have hg : g ≫ Z.subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  rw [← hg]
  exact surjective_pullbackSectionTop_comp_of_isIso g Z.subschemeι N hs

/-- Restriction of homogeneous forms is a linear map over the given field: the
coefficient action on projective sections is induced by its structure morphism. -/
noncomputable def restrictProjectiveForm {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (j : X ⟶ Proj (polyGrading k 3)) (hj : j ≫ projToSpecCoeff k 3 = s) (n : ℕ) :
    let M := twistingSheaf (polyGrading k 3) (n : ℤ)
    letI : Module k Γ((Scheme.Modules.pullback j).obj M, ⊤) := Module.compHom _ (baseRingMap s)
    polyGrading k 3 n →ₗ[k] Γ((Scheme.Modules.pullback j).obj M, ⊤) := by
  let M := twistingSheaf (polyGrading k 3) (n : ℤ)
  letI : Module k Γ((Scheme.Modules.pullback j).obj M, ⊤) := Module.compHom _ (baseRingMap s)
  let f : twistSectionsModule k 3 n →ₗ[k] Γ((Scheme.Modules.pullback j).obj M, ⊤) := {
    toFun := pullbackSectionTop j M
    map_add' := pullbackSectionTop_add j M
    map_smul' := fun c a => by
      have he := pullbackSectionTop_smul j M (baseRingMap (projToSpecCoeff k 3) c) a
      rw [baseRingMap_comp s (projToSpecCoeff k 3) j hj c] at he
      exact he }
  exact f.comp (degreeSectionLinear k 3 n)

/-- A principal hypersurface ideal whose restricted quadratic and cubic twists have,
respectively, ten and nineteen sections is generated by a nonzero cubic. -/
theorem degree_three_of_quadric_and_cubic_restriction_ranks {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (j : X ⟶ Proj (polyGrading k 3)) [IsClosedImmersion j]
    (hj : j ≫ projToSpecCoeff k 3 = s) (d : ℕ) (F : MvPolynomial (Fin 4) k) (hF : F.IsHomogeneous d)
    (hid : idealOfClosedSubscheme (polyGrading k 3) j = Ideal.span {F})
    (h2 : let M := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 3) (2 : ℤ));
      letI : Module k Γ(M, ⊤) := Module.compHom _ (baseRingMap s); Module.finrank k Γ(M, ⊤) = 10)
    (h3 : let M := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 3) (3 : ℤ));
      letI : Module k Γ(M, ⊤) := Module.compHom _ (baseRingMap s); Module.finrank k Γ(M, ⊤) = 19) :
    F ≠ 0 ∧ d = 3 := by
  classical
  let T (n : ℕ) := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 3) (n : ℤ))
  letI (n : ℕ) : Module k Γ(T n, ⊤) := Module.compHom _ (baseRingMap s)
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3
  letI (n : ℕ) := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 3) cov (n : ℤ)
  letI (n : ℕ) : Stacks.Ample.IsInvertibleModule X (T n) :=
    AlgebraicGeometry.isInvertible_pullbackObj j (twistingSheaf (polyGrading k 3) (n : ℤ))
  letI (n : ℕ) : Module.Finite k Γ(T n, ⊤) := moduleFinite_sections_of_isProper s (T n)
  let f (n : ℕ) : polyGrading k 3 n →ₗ[k] Γ(T n, ⊤) := restrictProjectiveForm s j hj n
  have hP2 : Module.finrank k (polyGrading k 3 2) = 10 := by
    rw [MvPolynomial.finrank_homogeneousSubmodule]; decide
  have hP3 : Module.finrank k (polyGrading k 3 3) = 20 := by
    rw [MvPolynomial.finrank_homogeneousSubmodule]; decide
  letI : Module.Finite k (polyGrading k 3 2) := Module.finite_of_finrank_pos (by omega)
  letI : Module.Finite k (polyGrading k 3 3) := Module.finite_of_finrank_pos (by omega)
  change Module.finrank k Γ(T 2, ⊤) = 10 at h2
  change Module.finrank k Γ(T 3, ⊤) = 19 at h3
  obtain ⟨Q, hQ, hQn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := f 3) (by rw [h3, hP3]; decide))
  have hQ0 : (Q : MvPolynomial (Fin 4) k) ≠ 0 := fun h => hQn (Subtype.ext h)
  have hmem := ProjectiveSpectrum.Proj.mem_idealOfClosedSubscheme (polyGrading k 3) j 3 Q
    ((pullbackGlobalSections_eq_pullbackSectionTop j (twistingSheaf (polyGrading k 3) (3 : ℤ))
      (degreeSection (polyGrading k 3) 3 Q)).trans hQ)
  rw [hid] at hmem
  have hdvd : F ∣ (Q : MvPolynomial (Fin 4) k) := Ideal.mem_span_singleton.mp hmem
  have hne : F ≠ 0 := by rintro rfl; exact hQ0 (zero_dvd_iff.mp hdvd)
  have hle : d ≤ 3 := by
    have h := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hQ0
    rw [hF.totalDegree hne, ((MvPolynomial.mem_homogeneousSubmodule _ _).1 Q.2).totalDegree hQ0] at h
    exact h
  refine ⟨hne, le_antisymm hle ?_⟩
  by_contra! hsmall
  let x := MvPolynomial.X (R := k) (0 : Fin 4)
  let B := F * x ^ (2 - d)
  have hB : B.IsHomogeneous 2 := by
    have hh := hF.mul ((MvPolynomial.isHomogeneous_X k (0 : Fin 4)).pow (2 - d))
    rwa [one_mul, show d + (2 - d) = 2 by omega] at hh
  let b : polyGrading k 3 2 := ⟨B, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hB⟩
  have hBne : B ≠ 0 := mul_ne_zero hne (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  have hm : B ∈ idealOfClosedSubscheme (polyGrading k 3) j := by
    rw [hid]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right F _)
  have hv := (ProjectiveSpectrum.Proj.mem_idealOfClosedSubscheme_iff (polyGrading k 3) j B).1 hm 2
  have hdecomp : DirectSum.decompose (polyGrading k 3) B 2 = b := Subtype.ext (DirectSum.decompose_of_mem_same _ b.2)
  rw [hdecomp] at hv
  have hvan : f 2 b = 0 := (pullbackGlobalSections_eq_pullbackSectionTop j
    (twistingSheaf (polyGrading k 3) (2 : ℤ)) (degreeSection (polyGrading k 3) 2 b)).symm.trans hv
  have hsur : Function.Surjective (f 2) :=
    (surjective_twist_restriction_hypersurface j d ⟨F, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hF⟩ hne hid 2).comp
      (bijective_degreeSectionLinear (A := k) 3 2).surjective
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f 2) (hP2.trans h2.symm)).2 hsur
  exact hBne (congrArg Subtype.val (hinj (show f 2 b = f 2 0 from hvan.trans (map_zero _).symm)))

end Hypersurface

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- The actual quadratic and cubic multiples of the degree-three anticanonical
bundle have respectively ten and nineteen independent sections. -/
theorem degreeThree_quadric_cubic_section_ranks (K : Divisor A.X) (hK : A.IsCanonical K)
    (hd : A.divisorPair K K = 3) (hamp : HasAmpleAnticanonicalDivisor A.s) :
    Module.finrank k (A.divisorSections ((2 : ℕ) • (-K))) = 10 ∧
      Module.finrank k (A.divisorSections ((3 : ℕ) • (-K))) = 19 := by
  have h2 := A.twice_rank_anticanonical_multiple K hK hamp 2
  have h3 := A.twice_rank_anticanonical_multiple K hK hamp 3
  rw [hd] at h2 h3
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul] at h2 h3
  omega

/-- The anticanonical morphism of a residual degree-three surface identifies it over
the original field with the actual zero scheme of a nonzero homogeneous cubic in
projective three-space. Its hyperplane bundle pulls back to the anticanonical bundle. -/
theorem degreeThree_anticanonical_cubic_model (hm : A.IsMinimal) (K : Divisor A.X)
    (hK : A.IsCanonical K) (hd : A.divisorPair K K = 3) (hamp : HasAmpleAnticanonicalDivisor A.s)
    (hn : ¬ A.HasCanonicalNegativeSmoothRationalPrime K) :
    ∃ (F : polyGrading k 3 3) (_ : (F : MvPolynomial (Fin 4) k) ≠ 0),
      let P := AlgebraicGeometry.Proj (polyGrading k 3)
      letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 3)
        (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3) (3 : ℤ)
      let I := zeroScheme P (twistingSheaf (polyGrading k 3) 3) (degreeSection (polyGrading k 3) 3 F)
      ∃ g : A.X ≅ I.subscheme, g.hom ≫ I.subschemeι ≫ projToSpecCoeff k 3 = A.s ∧
        Nonempty ((Scheme.Modules.pullback (g.hom ≫ I.subschemeι)).obj
          (twistingSheaf (polyGrading k 3) 1) ≅ (-K).divisorialSheaf) ∧
        idealOfClosedSubscheme (polyGrading k 3) (g.hom ≫ I.subschemeι) = Ideal.span {(F : MvPolynomial (Fin 4) k)} := by
  classical
  let H := -K
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let c := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm H
  letI := c.isInvertibleModule_divisorialSheaf
  let L := H.divisorialSheaf
  let S := Spec (.of k)
  let m := (polynomialComparison k 3).iso
  obtain ⟨b, φ, e, hφc, hφ, _, d, F, hF, hid⟩ :=
    A.degreeThree_anticanonical_closed_hypersurface hm K hK hd hamp hn
  letI : IsClosedImmersion φ := hφc
  let j := φ ≫ m.hom
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (φ ≫ m.hom))
  have hj : j ≫ projToSpecCoeff k 3 = A.s := by
    change (φ ≫ (polynomialComparison k 3).iso.hom) ≫ _ = _
    rw [Category.assoc, Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff, hφ]
  have he : (Scheme.Modules.pullback m.inv).obj (projectiveSpaceTwistingSheaf 3 S) ≅
      twistingSheaf (polyGrading k 3) 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 3)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 3 1
  have hjφ : j ≫ m.inv = φ := by simp [j]
  let M : (AlgebraicGeometry.Proj (polyGrading k 3)).Modules := twistingSheaf (polyGrading k 3) 1
  let e1 : (Scheme.Modules.pullback j).obj M ≅ L :=
    (Scheme.Modules.pullback j).mapIso he.symm ≪≫ (Scheme.Modules.pullbackComp j m.inv).app _ ≪≫
      (Scheme.Modules.pullbackCongr hjφ).app _ ≪≫ e
  let cov := Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 3
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 3) cov 1
  letI : Stacks.Ample.IsInvertibleModule A.X ((Scheme.Modules.pullback j).obj M) :=
    AlgebraicGeometry.isInvertible_pullbackObj j M
  let T (n : ℕ) := (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 3) (n : ℤ))
  letI (n : ℕ) : Module k Γ(T n, ⊤) := Module.compHom _ (baseRingMap A.s)
  have hrank (n : ℕ) : Module.finrank k Γ(T n, ⊤) = Module.finrank k (A.divisorSections (n • H)) := by
    obtain ⟨en⟩ := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.nonempty_tensorPowModule_iso_twistingSheaf
      (polyGrading k 3) cov (n : ℤ)
    obtain ⟨ed⟩ := MMP.LcBpf.nonempty_tensorPowModule_iso_divisorialSheaf H c n
    let i : T n ≅ (n • H).divisorialSheaf := (Scheme.Modules.pullback j).mapIso en.symm ≪≫
      Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso j M n ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso A.X _ _ e1 n ≪≫ ed
    let G := SheafOfModules.evaluation A.X.ringCatSheaf (Opposite.op (⊤ : A.X.Opens)) ⋙
      ModuleCat.restrictScalars (baseRingMap A.s)
    exact (G.mapIso i).toLinearEquiv.finrank_eq
  obtain ⟨r2, r3⟩ := A.degreeThree_quadric_cubic_section_ranks K hK hd hamp
  obtain ⟨hF₀, rfl⟩ := degree_three_of_quadric_and_cubic_restriction_ranks A.s j hj d F hF hid
    ((hrank 2).trans r2) ((hrank 3).trans r3)
  let f : polyGrading k 3 3 := ⟨F, (MvPolynomial.mem_homogeneousSubmodule _ _).2 hF⟩
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 3) cov (3 : ℤ)
  let I := zeroScheme (AlgebraicGeometry.Proj (polyGrading k 3)) (twistingSheaf (polyGrading k 3) 3)
    (degreeSection (polyGrading k 3) 3 f)
  have hz : j.ker = I := ProjectiveSpectrum.Proj.projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span k 4 j f hid
  let g := IsClosedImmersion.lift I.subschemeι j (by rw [Scheme.IdealSheafData.ker_subschemeι, hz])
  letI : IsIso g := IsClosedImmersion.isIso_lift _ _ (by rw [Scheme.IdealSheafData.ker_subschemeι, hz])
  have hg : g ≫ I.subschemeι = j := IsClosedImmersion.lift_fac _ _ _
  refine ⟨f, hF₀, asIso g, ?_, ?_, ?_⟩
  · change g ≫ I.subschemeι ≫ _ = _
    rw [← Category.assoc, hg, hj]
  · change Nonempty ((Scheme.Modules.pullback (g ≫ I.subschemeι)).obj M ≅ L)
    rw [hg]
    exact ⟨e1⟩
  · change idealOfClosedSubscheme (polyGrading k 3) (g ≫ I.subschemeι) = _
    have congrIdeal {v w : A.X ⟶ AlgebraicGeometry.Proj (polyGrading k 3)}
        [IsClosedImmersion v] [IsClosedImmersion w] (h : v = w) :
        idealOfClosedSubscheme (polyGrading k 3) v = idealOfClosedSubscheme (polyGrading k 3) w := by
      cases h
      rfl
    exact (congrIdeal hg).trans hid

end CastelnuovoSurface
end DelPezzo
