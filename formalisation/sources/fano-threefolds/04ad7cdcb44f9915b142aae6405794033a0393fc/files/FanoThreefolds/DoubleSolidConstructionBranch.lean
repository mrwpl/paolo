import FanoThreefolds.DoubleSolidProposal
import MMP.AlgebraicGeometry.Divisor.CyclicCoverCharts
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.HypersurfaceCohomology
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.Algebra.Polynomial.Eval.Coeff
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] FanoThreefolds.doubleSolidCyclicLineInvertible

namespace FanoThreefolds

/-- On an affine open the values of the dual line on a regular section generate
the actual ideal of its zero scheme. -/
theorem doubleSolid_span_dualEval {X : Scheme.{u}} [IsIntegral X] (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (hs : s ≠ 0) (U : X.affineOpens) :
    (Ideal.span (Set.range ((dualEvalHom L s).val.app (op U.1))) : Ideal Γ(X, U.1)) =
      (zeroScheme X L s).ideal U := by
  let Z := zeroScheme X L s
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact evalAt_mem_zeroScheme_ideal L s U t
  · intro a ha
    obtain ⟨b, hb⟩ := (Stacks.Divisors.mem_ideal_iff_exists_idealSheafSection Z U a).1 ha
    obtain ⟨t, ht⟩ := surjective_zeroSchemeIdealHom_app L s
      (fun V _ _ eq => eq_of_smul_map_le_top_eq_of_isIntegral L s hs V eq) U.1 b
    apply Ideal.subset_span
    refine ⟨t, (idealSheafSection_zeroSchemeIdealHom L s U.1 t).symm.trans ?_⟩
    exact (congrArg (fun y => Stacks.Divisors.idealSheafSection Z (V := U.1) y) ht).trans hb

set_option maxRecDepth 6000 in
/-- The ideal cut out by cyclic-cover multiplication is the ideal of the given
ordinary homogeneous quartic equation, including its scheme structure. -/
theorem doubleSolid_quartic_branch_agreement {k : Type u} [Field k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0) : QuarticBranchIdealAgreement F := by
  let P := DoubleSolidBase k
  let L := doubleSolidTwist k 4
  let s := degreeSection (polyGrading k 3) 4 F
  let e := doubleSolidSquareDualIso k
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 (doubleSolidTwistInvertible k 4)
  apply Scheme.IdealSheafData.ext
  funext U
  rw [MMP.Mori.zeroSchemeIdeal_ideal_eq_span_range]
  have rng : (Set.range ((doubleSolidQuarticPairing F).val.app (op U.1)) : Set Γ(P,U.1)) =
      (Set.range ((dualEvalHom L s).val.app (op U.1)) : Set Γ(P,U.1)) := by
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.hom.val.app (op U.1) z, rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨e.inv.val.app (op U.1) z, ?_⟩
      apply congrArg ((dualEvalHom L s).val.app (op U.1))
      exact (((_root_.SheafOfModules.evaluation P.ringCatSheaf (op U.1)).mapIso e).toLinearEquiv.apply_symm_apply z)
  exact (congrArg (fun t : Set Γ(P, U.1) => Ideal.span t) rng).trans
    (doubleSolid_span_dualEval L s (degreeSection_ne_zero k 3 4 F hF) U)

theorem doubleSolid_affineIdealEq {P : Scheme.{u}} {I J : P.IdealSheafData}
    (h : I = J) (U : P.affineOpens) : I.ideal U = J.ideal U :=
  congrArg (fun A : P.IdealSheafData => A.ideal U) h

end FanoThreefolds

end

section

open Polynomial
universe u

namespace FanoThreefolds

/-- An infinitesimal lift of the odd root from zero has square zero. Thus a lift
to the smooth quadratic algebra already induces a lift on the branch algebra. -/
theorem doubleSolid_formallySmooth_branch_of_root {K R S D : Type u}
    [CommRing K] [CommRing R] [CommRing S] [CommRing D]
    [Algebra K R] [Algebra K S] [Algebra K D] [Algebra.FormallySmooth K S]
    (b : R →ₐ[K] S) (d : R →ₐ[K] D) (j : S →ₐ[K] D)
    (sur : Function.Surjective d) (fac : j.comp b = d)
    (a : R) (t : S) (kt : RingHom.ker d.toRingHom = Ideal.span {a})
    (branch : j t = 0) (sq : t ^ 2 = b a) : Algebra.FormallySmooth K D := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro A _ _ I hI f
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective K S I hI (f.comp j)
  have hit : g t ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ((Ideal.Quotient.mkₐ K I).comp g) t = 0
    rw [hg, AlgHom.comp_apply, branch, map_zero]
  have sq0 : g t ^ 2 = 0 := by
    have mem : g t ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hit 2
    rwa [hI, Ideal.mem_bot] at mem
  have hk : RingHom.ker d.toRingHom ≤ RingHom.ker (g.comp b).toRingHom := by
    rw [kt]
    apply (Ideal.span_singleton_le_iff_mem _).2
    change g (b a) = 0
    rwa [← sq, map_pow]
  refine ⟨d.liftOfSurjective sur (g.comp b) hk, AlgHom.ext fun z => ?_⟩
  obtain ⟨x, rfl⟩ := sur z
  rw [AlgHom.comp_apply, AlgHom.liftOfSurjective_apply]
  exact (AlgHom.congr_fun hg (b x)).trans (congrArg f (AlgHom.congr_fun fac x))

/-- Chart form of the lifting argument. The quotient at the zero odd
coordinate is constructed from the monic polynomial presentation. -/
theorem doubleSolid_formallySmooth_branch_chart {K R S D : Type u}
    [CommRing K] [CommRing R] [CommRing S] [CommRing D]
    (c : K →+* R) (φ : R[X] →+* S) (ψ : R →+* D) (a : R)
    (sφ : Function.Surjective φ) (sψ : Function.Surjective ψ)
    (kφ : RingHom.ker φ = Ideal.span {Polynomial.X ^ 2 - C a}) (kψ : RingHom.ker ψ = Ideal.span {a})
    (smooth : ((φ.comp C).comp c).FormallySmooth) : (ψ.comp c).FormallySmooth := by
  letI : Algebra K R := c.toAlgebra
  letI : Algebra K S := ((φ.comp C).comp c).toAlgebra
  letI : Algebra K D := (ψ.comp c).toAlgebra
  letI : Algebra.FormallySmooth K S := smooth.toAlgebra
  let b : R →ₐ[K] S := { toRingHom := φ.comp C, commutes' := fun _ => rfl }
  let d : R →ₐ[K] D := { toRingHom := ψ, commutes' := fun _ => rfl }
  let ψ₀ : R[X] →+* D := ψ.comp Polynomial.constantCoeff
  have ψa : ψ a = 0 := (RingHom.mem_ker.mp (kψ ▸ Ideal.subset_span (Set.mem_singleton _)))
  have ker : RingHom.ker φ ≤ RingHom.ker ψ₀ := by
    rw [kφ]
    apply (Ideal.span_singleton_le_iff_mem _).2
    simp [RingHom.mem_ker, ψ₀, ψa]
  let j₀ := φ.liftOfSurjective sφ ⟨ψ₀, ker⟩
  have jφ (x : R[X]) : j₀ (φ x) = ψ₀ x := RingHom.liftOfSurjective_comp_apply φ sφ _ x
  let j : S →ₐ[K] D :=
    { toRingHom := j₀
      commutes' := fun x => by
        change j₀ (φ (C (c x))) = ψ (c x)
        rw [jφ]
        simp [ψ₀] }
  have fac : j.comp b = d := by
    ext x
    change j₀ (φ (C x)) = ψ x
    rw [jφ]
    simp [ψ₀]
  have hroot : φ (Polynomial.X ^ 2 - C a) = 0 :=
    RingHom.mem_ker.mp (kφ ▸ Ideal.subset_span (Set.mem_singleton _))
  exact doubleSolid_formallySmooth_branch_of_root b d j sψ fac a (φ Polynomial.X) kψ
    ((jφ Polynomial.X).trans (by simp [ψ₀])) (by simpa [b, sub_eq_zero] using hroot)

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidCyclicLineInvertible

namespace FanoThreefolds

private theorem solidAppOverField {X P S : Scheme.{u}} (f : X ⟶ P) (p : P ⟶ S) (U : P.Opens) :
    (f.app U).hom.comp (p.appLE ⊤ U (by simp)).hom =
      ((f ≫ p).appLE ⊤ (f ⁻¹ᵁ U) (by simp)).hom := by
  let c := p.appLE ⊤ U (by simp)
  apply congrArg (fun m : Γ(S, ⊤) ⟶ Γ(X, f ⁻¹ᵁ U) => m.hom)
  exact (congrArg (fun g => c ≫ g) (f.app_eq_appLE (U := U))).trans
    (Scheme.Hom.appLE_comp_appLE f p ⊤ U (f ⁻¹ᵁ U) (by simp) le_rfl)

/-- Smoothness of the original cover implies smoothness of its actual polynomial
branch scheme. Locally its coordinate algebra is recovered by killing the odd
root in a quadratic chart, where the infinitesimal lifting test applies. -/
theorem doubleSolid_branch_smooth_of_smooth {k : Type u} [Field k]
    (F : polyGrading k 3 4) (hF : F.val ≠ 0)
    (hs : Smooth (quarticDoubleProjection F ≫ projToSpecCoeff k 3)) :
    IsSmoothQuarticBranch F := by
  let P := DoubleSolidBase k
  let D := doubleSolidQuarticIdeal F
  let d := D.subschemeι
  let π := quarticDoubleProjection F
  let p := projToSpecCoeff k 3
  let N := doubleSolidTwist k (-2)
  let σ := doubleSolidQuarticPairing F
  letI : Smooth (π ≫ p) := hs
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ
  letI : SmoothOfRelativeDimension 3 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 3
  letI : Smooth p := SmoothOfRelativeDimension.smooth (n := 3) (f := p)
  letI : LocallyOfFinitePresentation (d ≫ p) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have eqD : MMP.Mori.zeroSchemeIdeal N 2 σ = D := doubleSolid_quartic_branch_agreement F hF
  have loc (z : D.subscheme) : ∃ V : D.subscheme.affineOpens, z ∈ V.1 ∧
      ((d ≫ p).appLE ⊤ V.1 le_top).hom.Smooth := by
    obtain ⟨U, hz, a, φ, hφ, hφC, hker, hbranch⟩ :=
      MMP.Mori.exists_cyclicCover_chart N 2 σ (d z)
    refine ⟨⟨d ⁻¹ᵁ U.1, U.2.preimage d⟩, hz, RingHom.smooth_def.2 ⟨?_, ?_⟩⟩
    · have ideal : D.ideal U = Ideal.span {a} :=
        (doubleSolid_affineIdealEq (P := P) eqD.symm U).trans hbranch
      have cov := (π ≫ p).smooth_appLE (isAffineOpen_top _) (U.2.preimage π) le_top
      rw [← solidAppOverField d p U.1]
      apply doubleSolid_formallySmooth_branch_chart (p.appLE ⊤ U.1 le_top).hom φ
        (d.app U.1).hom a hφ (D.subschemeι_app_surjective U) hker
        ((D.ker_subschemeι_app U).trans ideal)
      rw [hφC, solidAppOverField π p U.1]
      exact (RingHom.smooth_def.1 cov).1
    · exact (d ≫ p).finitePresentation_appLE (isAffineOpen_top _) (U.2.preimage d) le_top
  choose V hV smoothV using loc
  change Smooth (d ≫ p)
  exact HasRingHomProperty.of_iSup_eq_top (Q := RingHom.Smooth) V
    (eq_top_iff.mpr fun z _ => Opens.mem_iSup.mpr ⟨z, hV z⟩) smoothV

end FanoThreefolds

end

