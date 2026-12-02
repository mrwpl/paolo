import DelPezzo.CastelnuovoCartierPencil
import DelPezzo.CastelnuovoCubicDegree
import DelPezzo.CastelnuovoIncidenceRuling
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
import StacksFrontier.AlgebraicGeometry.Divisors.CanonicalSectionNonvanishing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Divisors (IsEffectiveCartierDivisor modulesInvertibleSheaf canonicalSection)
open Stacks.ProjectiveFromSections (GeneratesStalks nvCover)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace DelPezzo

/-- Vanishing irregularity lifts every section of the normal bundle of an effective
Cartier divisor to a section of its line bundle on the surface. -/
theorem surjective_cartier_normal_restriction {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (h1 : Subsingleton (cohomologyOverField k s
      (SheafOfModules.unit X.ringCatSheaf) 1)) (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] :
    Function.Surjective (pullbackGlobalSections D.subschemeι (modulesInvertibleSheaf D)) := by
  let L := modulesInvertibleSheaf D
  let i := D.subschemeι
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L
  obtain ⟨_, hseq⟩ := Stacks.Divisors.isShortExactUnitSequence_canonicalSections D
  have h : Function.Surjective (g.app ⊤) :=
    (exact_global_sections_of_subsingleton_h1 s hseq h1).1
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, (AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_unit i L x).trans hx⟩

private theorem exists_generating_sections_rational_curve {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p] [IsCurve k p] [IsIntegral Y]
    (M : Y.Modules) [hM : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (n : ℕ) (hg : genus p = 0)
    (hm : invertibleCurveDegree k p (IsCurve.topologicalKrullDim_eq_one (k := k) (f := p)).le M = n) :
    ∃ b : Fin (n+1) → Γ(M, ⊤), GeneratesStalks b := by
  classical
  let d := IsCurve.topologicalKrullDim_eq_one (k := k) (f := p)
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) := structureSheaf_global_constants p
  let S : CohenMacaulayCurveSituation.{u} := { k := k, X := Y, f := p, dimension_one := d }
  have hgen := S.isGeneratedByGlobalSections_of_two_mul_genus_le M (show
    2 * (genus p : ℤ) ≤ invertibleCurveDegree k p d.le M by rw [hg, hm]; omega)
  letI : Subsingleton (cohomologyOverField k p M 1) := ModuleCat.subsingleton_of_isZero
    (isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree k p M hM
      (by rw [hg, hm]; omega))
  have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k p d.le M
  have h₁ : Module.finrank k (cohomologyOverField k p M 1) = 0 := Module.finrank_zero_of_subsingleton
  rw [h₁, Nat.cast_zero, sub_zero, hm, hg] at rr
  letI : Module k Γ(M, ⊤) := Module.compHom _ (baseRingMap p)
  letI : Module.Finite k Γ(M, ⊤) := moduleFinite_sections_of_isProper p M
  have hdim : Module.finrank k Γ(M, ⊤) = n+1 := by
    have h : Module.finrank k (cohomologyOverField k p M 0) = Module.finrank k Γ(M, ⊤) :=
      (cohomologyOverFieldZeroIsoSections k p M).toLinearEquiv.finrank_eq
    omega
  let b := Module.finBasisOfFinrankEq k Γ(M, ⊤) hdim
  refine ⟨b, ?_⟩
  rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
  apply generatesStalks_of_span_eq_top p M _
  · intro y
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨ULift.up j, rfl⟩) (b.mem_span y)
  · exact generatesStalks_id_of_isGeneratedByGlobalSections M hgen

/-- A generating system on the Cartier divisor lifts to generators everywhere after
adjoining its canonical section. The latter generates off the divisor. -/
theorem exists_generating_sections_of_cartier_restriction {X : Scheme.{u}}
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] {n : ℕ}
    (b : Fin n → Γ((Scheme.Modules.pullback D.subschemeι).obj (modulesInvertibleSheaf D), ⊤))
    (hb : GeneratesStalks b)
    (hs : Function.Surjective (pullbackGlobalSections D.subschemeι (modulesInvertibleSheaf D))) :
    ∃ v : Fin (n+1) → Γ(modulesInvertibleSheaf D, ⊤), v 0 = canonicalSection D ∧ GeneratesStalks v := by
  classical
  let L := modulesInvertibleSheaf D
  choose v hv using fun i => hs (b i)
  let t : Fin (n+1) → Γ(L, ⊤) :=
    Fin.cons (α := fun _ : Fin (n+1) => Γ(L, ⊤)) (canonicalSection D) v
  refine ⟨t, rfl, Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem t fun x => ?_⟩
  by_cases hx : x ∈ Set.range D.subschemeι
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨j, hj⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks b hb y
    refine ⟨j.succ, ?_⟩
    change y ∈ nonvanishingOpen D.subscheme ((Scheme.Modules.pullback D.subschemeι).obj L) (b j) at hj
    rw [← hv j, Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections] at hj
    change D.subschemeι y ∈ nonvanishingOpen X L (t j.succ)
    change D.subschemeι y ∈ nonvanishingOpen X L (v j) at hj
    have ht : t j.succ = v j :=
      Fin.cons_succ (α := fun _ : Fin (n+1) => Γ(L, ⊤)) (canonicalSection D) v j
    exact (congrArg (fun z : Γ(L, ⊤) => D.subschemeι y ∈ nonvanishingOpen X L z) ht).mpr hj
  · refine ⟨0, ?_⟩
    have h : x ∈ (D.supportSet)ᶜ := fun hy =>
      hx (D.range_subschemeι.symm.subset (D.mem_supportSet_iff_mem_support.mp hy))
    have hn := (Stacks.Divisors.nonvanishingLocus_canonicalSections D).symm.subset h
    exact (nonvanishingLocus_sectionsOfTop_eq (modulesInvertibleSheaf D) (canonicalSection D)).subset hn

/-- Finite generating sections give a morphism to the polynomial Proj over the actual
field, with the hyperplane bundle pulling back to the supplied invertible module. -/
theorem exists_polynomialProj_map_of_generates {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {n : ℕ} (v : Fin (n+1) → Γ(L, ⊤)) (hv : GeneratesStalks v) :
    ∃ q : X ⟶ AlgebraicGeometry.Proj (polyGrading k n), q ≫ projToSpecCoeff k n = s ∧
      Nonempty ((Scheme.Modules.pullback q).obj (twistingSheaf (polyGrading k n) 1) ≅ L) := by
  let S := Spec (.of k)
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver v hv s
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom n S = s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst v hv s
  obtain ⟨e, _⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver v hv s
  let m := (polynomialComparison k n).iso
  let q := φ ≫ m.hom
  have hq : q ≫ projToSpecCoeff k n = s := by
    change (φ ≫ (polynomialComparison k n).iso.hom) ≫ _ = _
    rw [Category.assoc, Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff, hφ]
  let he : (Scheme.Modules.pullback m.inv).obj (projectiveSpaceTwistingSheaf n S) ≅
      twistingSheaf (polyGrading k n) 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k n)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k n 1
  have hφq : q ≫ m.inv = φ := by simp [q]
  exact ⟨q, hq, ⟨(Scheme.Modules.pullback q).mapIso he.symm ≪≫
    (Scheme.Modules.pullbackComp q m.inv).app _ ≪≫ (Scheme.Modules.pullbackCongr hφq).app _ ≪≫ e⟩⟩

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- The lifted complete system on a smooth rational curve of square n gives a morphism
to projective (n+1)-space on the original surface. -/
theorem exists_rational_prime_system (C : MMP.Mori.PrimeDivisor A.X)
    (hC : MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf) (n : ℕ)
    (hsq : A.primeDegree (Finsupp.single C 1) C = n) :
    ∃ q : A.X ⟶ AlgebraicGeometry.Proj (polyGrading k (n+1)), q ≫ projToSpecCoeff k (n+1) = A.s ∧
      Nonempty ((Scheme.Modules.pullback q).obj (twistingSheaf (polyGrading k (n+1)) 1) ≅
        Divisor.divisorialSheaf (Finsupp.single C 1 : Divisor A.X)) := by
  let I := C.idealSheaf
  let j := I.subschemeι
  let p := j ≫ A.s
  let H : Divisor A.X := Finsupp.single C 1
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm H
  letI : IsEffectiveCartierDivisor I :=
    MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme sm C
  let L := modulesInvertibleSheaf I
  let M := (Scheme.Modules.pullback j).obj L
  letI := hc.isInvertibleModule_divisorialSheaf
  obtain ⟨e⟩ := MMP.Threefold.Resolution.nonempty_divisorialSheaf_single_iso_invertibleSheaf' C
    (inferInstanceAs (IsEffectiveCartierDivisor I)) hc
  obtain ⟨ep, hep⟩ := polynomialProjectiveLineIso_of_isSmoothRationalCurve A.s I hC
  have hp : ep.symm.hom ≫ projToSpecCoeff k 1 = p :=
    (congrArg (ep.inv ≫ ·) hep.symm).trans (ep.inv_hom_id_assoc p)
  letI : IsIntegral I.subscheme := C.integral
  letI : IsCurve k p := isCurve_of_iso_projectiveLine p ep.symm hp
  have hg := genus_of_iso_projectiveLine p ep.symm hp
  have hd : invertibleCurveDegree k p (IsCurve.topologicalKrullDim_eq_one (k := k) (f := p)).le M = n :=
    (invertibleCurveDegree_eq_of_iso k p _ ((Scheme.Modules.pullback j).mapIso e)).symm.trans hsq
  obtain ⟨b, hb⟩ := exists_generating_sections_rational_curve p M n hg hd
  obtain ⟨v, _, hv⟩ := exists_generating_sections_of_cartier_restriction I b hb
    (surjective_cartier_normal_restriction A.s A.h1 I)
  obtain ⟨q, hq, ⟨eq⟩⟩ := exists_polynomialProj_map_of_generates A.s L v hv
  exact ⟨q, hq, ⟨eq ≪≫ e.symm⟩⟩

/-- The pencil of a smooth rational prime of square zero on the surface. -/
theorem exists_squareZero_prime_pencil (C : MMP.Mori.PrimeDivisor A.X)
    (hC : MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf)
    (hsq : A.primeDegree (Finsupp.single C 1) C = 0) :
    ∃ q : A.X ⟶ AlgebraicGeometry.Proj (polyGrading k 1), q ≫ projToSpecCoeff k 1 = A.s ∧
      Nonempty ((Scheme.Modules.pullback q).obj (twistingSheaf (polyGrading k 1) 1) ≅
        Divisor.divisorialSheaf (Finsupp.single C 1 : Divisor A.X)) :=
  A.exists_rational_prime_system C hC 0 hsq

end CastelnuovoSurface

end DelPezzo
