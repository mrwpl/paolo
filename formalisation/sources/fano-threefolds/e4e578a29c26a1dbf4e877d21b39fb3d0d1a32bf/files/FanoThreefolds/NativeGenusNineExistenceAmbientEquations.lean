import FanoThreefolds.NativeGenusNineExistenceFibres
import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Localization
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceFinitePresentation
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.IdealOfClosedSubscheme (idealOfClosedSubscheme)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
noncomputable section

private theorem formLine (R : Type u) [CommRing R] (d : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading R 13))
      (twistingSheaf (polyGrading R 13) d) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 13) d
attribute [local instance] formLine

def formIdeal (R : Type u) [CommRing R] {d : ℕ} (a : polyGrading R 13 d) :
    (AlgebraicGeometry.Proj (polyGrading R 13)).IdealSheafData :=
  zeroScheme _ (twistingSheaf (polyGrading R 13) (d : ℤ)) (degreeSection _ d a)

def mapForm {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    {d : ℕ} (a : polyGrading R 13 d) : polyGrading S 13 d :=
  ⟨MvPolynomial.map f a.val, a.property.map f⟩

theorem comap_formIdeal {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    {d : ℕ} (a : polyGrading R 13 d) :
    (formIdeal R a).comap (projModelMap 13 h) = formIdeal S (mapForm h a) := by
  let f := projModelMap 13 h
  let L : (AlgebraicGeometry.Proj (polyGrading R 13)).Modules := twistingSheaf (polyGrading R 13) (d : ℤ)
  let M : (AlgebraicGeometry.Proj (polyGrading S 13)).Modules := twistingSheaf (polyGrading S 13) (d : ℤ)
  let e : (Scheme.Modules.pullback f).obj L ≅ M := projModelTwistTransport 13 h d
  let z := degreeSection (polyGrading R 13) d a
  letI : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback f).obj L) := isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) = degreeSection _ d (mapForm h a) :=
    (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L, ⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans
        (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection 13 h d a)
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(M, ⊤) => zeroScheme (AlgebraicGeometry.Proj (polyGrading S 13)) M w) transport))

abbrev pivotOpen (R : Type u) [CommRing R] (t : Fin 14) :
    (AlgebraicGeometry.Proj (polyGrading R 13)).affineOpens :=
  ⟨Proj.basicOpen (polyGrading R 13) (X t), isAffineOpen_basicOpen_X (R := R) t⟩

theorem formIdeal_pivot (R : Type u) [CommRing R] {d : ℕ} (a : polyGrading R 13 d) (t : Fin 14) :
    (formIdeal R a).ideal (pivotOpen R t) = Ideal.span {sectionsChartEquiv R t (dehomCoeff R t a.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (formIdeal R a), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme R a _ (Scheme.IdealSheafData.ker_subschemeι _) t

theorem forms_pivot (R : Type u) [CommRing R] {ι : Type*} (d : ι → ℕ)
    (a : ∀ i, polyGrading R 13 (d i)) (t : Fin 14) :
    (⨆ i, formIdeal R (a i)).ideal (pivotOpen R t) =
      (Ideal.span (Set.range fun i => dehomCoeff R t (a i).val)).map (sectionsChartEquiv R t).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup, Ideal.map_iSup]
  exact iSup_congr (fun i => by rw [Ideal.map_span, Set.image_singleton, formIdeal_pivot] <;> rfl)

abbrev AmbientEquation (k : Type u) [Field k] :=
  Σ d : ℕ, {a : polyGrading k 13 d //
    a.val ∈ idealOfClosedSubscheme (polyGrading k 13) (lagrangianIdeal k).subschemeι}

def ambientChartIdeal (k : Type u) [Field k] (t : Fin 14) : Ideal (MvPolynomial (Fin 13) k) :=
  Ideal.span (Set.range (fun a : AmbientEquation k => dehomCoeff k t a.2.1.val))

theorem ambientPresentation_kernel (k : Type u) [Field k] (t : Fin 14) :
    RingHom.ker (chartPresentation (lagrangianIdeal k).subschemeι t) = ambientChartIdeal k t := by
  let j := (lagrangianIdeal k).subschemeι
  let A := polyGrading k 13
  apply le_antisymm
  · intro s hs
    change sectionsChartEquiv k t s ∈ RingHom.ker (j.app (Proj.basicOpen A (X t))).hom at hs
    obtain ⟨d, a, ha, rep⟩ :=
      (ProjectiveSpectrum.Proj.projectiveSpace_mem_ker_app_basicOpen_iff k 14 j t _).mp hs
    let b : AmbientEquation k := ⟨d, ⟨a.val, by simpa using a.property⟩, ha⟩
    have repr : dehomCoeff k t b.2.1.val = s := (sectionsChartEquiv k t).injective
      ((sectionsChartEquiv_dehomCoeff k t d a.val a.property).trans rep)
    exact Ideal.subset_span ⟨b, repr⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨b, rfl⟩
    let a := b.2.1
    change sectionsChartEquiv k t (dehomCoeff k t a.val) ∈
      RingHom.ker (j.app (Proj.basicOpen A (X t))).hom
    apply (ProjectiveSpectrum.Proj.projectiveSpace_mem_ker_app_basicOpen_iff k 14 j t _).mpr
    have deg : a.val ∈ A (b.1 • 1) := by simpa [A] using a.property
    exact ⟨b.1, ⟨a.val, deg⟩, b.2.2, (sectionsChartEquiv_dehomCoeff k t b.1 a.val deg).symm⟩

private theorem mappedPresentation (k : Type u) [Field k]
    (I : (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData) (t : Fin 14) :
    (RingHom.ker (chartPresentation I.subschemeι t)).map (sectionsChartEquiv k t).toRingHom =
      I.subschemeι.ker.ideal (pivotOpen k t) := by
  rw [Scheme.Hom.ker_apply]
  change ((RingHom.ker (I.subschemeι.app (pivotOpen k t).1).hom).comap (sectionsChartEquiv k t).toRingHom).map
    (sectionsChartEquiv k t).toRingHom = _
  exact Ideal.map_comap_of_surjective _ (sectionsChartEquiv k t).surjective _

private theorem ambient_pivot (k : Type u) [Field k] (t : Fin 14) :
    (lagrangianIdeal k).ideal (pivotOpen k t) =
      (ambientChartIdeal k t).map (sectionsChartEquiv k t).toRingHom :=
  (congrArg (fun I : (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData => I.ideal (pivotOpen k t))
    (Scheme.IdealSheafData.ker_subschemeι (lagrangianIdeal k)).symm).trans
    ((mappedPresentation k (lagrangianIdeal k) t).symm.trans
      (congrArg (Ideal.map (sectionsChartEquiv k t).toRingHom) (ambientPresentation_kernel k t)))

theorem ambient_from_equations (k : Type u) [Field k] :
    lagrangianIdeal k = ⨆ a : AmbientEquation k, formIdeal k a.2.1 := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (pivotOpen k) (iSup_basicOpen_X_eq_top k 13)
  exact fun t => (ambient_pivot k t).trans
    (forms_pivot k (fun a : AmbientEquation k => a.1) (fun a => a.2.1) t).symm

theorem relativeAmbient_from_equations (k : Type u) [Field k] :
    ringAmbient (Coeff k) = ⨆ a : AmbientEquation k, formIdeal (Coeff k) (mapForm C a.2.1) := by
  let f := projModelMap 13 (C : k →+* Coeff k)
  let pull := fun I : (AlgebraicGeometry.Proj (polyGrading k 13)).IdealSheafData => I.comap f
  calc
    ringAmbient (Coeff k) = pull (lagrangianIdeal k) :=
      (ringAmbient_comap (C : k →+* Coeff k)).symm.trans
        (congrArg pull (ringAmbient_field k))
    _ = pull (⨆ a : AmbientEquation k, formIdeal k a.2.1) :=
      congrArg pull (ambient_from_equations k)
    _ = ⨆ a : AmbientEquation k, pull (formIdeal k a.2.1) :=
      Claude20261209.GenusEight.Ring.comap_iSup f (fun a : AmbientEquation k => formIdeal k a.2.1)
    _ = _ := iSup_congr (fun a : AmbientEquation k => comap_formIdeal (C : k →+* Coeff k) a.2.1)

theorem dehom_map {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S)
    (t : Fin 14) (p : MvPolynomial (Fin 14) R) :
    MvPolynomial.map h (dehomCoeff R t p) = dehomCoeff S t (MvPolynomial.map h p) := by
  have eqn : (MvPolynomial.map h).comp (dehomCoeff R t) = (dehomCoeff S t).comp (MvPolynomial.map h) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [dehomCoeff_eq_aeval]
    · intro j; cases e : finSuccEquiv' t j <;> simp [dehomCoeff_eq_aeval, e]
  exact RingHom.congr_fun eqn p

theorem relativeAmbient_pivot (k : Type u) [Field k] (t : Fin 14) :
    (ringAmbient (Coeff k)).ideal (pivotOpen (Coeff k) t) =
      ((ambientChartIdeal k t).map (MvPolynomial.map C)).map (sectionsChartEquiv (Coeff k) t).toRingHom := by
  let f := MvPolynomial.map (σ := Fin 13) (C : k →+* Coeff k)
  have span : (ambientChartIdeal k t).map f =
      Ideal.span (Set.range (fun a : AmbientEquation k => dehomCoeff (Coeff k) t (mapForm C a.2.1).val)) := by
    rw [ambientChartIdeal, Ideal.map_span, ← Set.range_comp]
    apply congrArg Ideal.span
    apply congrArg Set.range
    exact funext (fun a : AmbientEquation k => dehom_map (C : k →+* Coeff k) t a.2.1.val)
  exact (congrArg (fun I : (AlgebraicGeometry.Proj (polyGrading (Coeff k) 13)).IdealSheafData =>
    I.ideal (pivotOpen (Coeff k) t)) (relativeAmbient_from_equations k)).trans
    ((forms_pivot (Coeff k) (fun a : AmbientEquation k => a.1)
      (fun a => mapForm (C : k →+* Coeff k) a.2.1) t).trans
      (congrArg (Ideal.map (sectionsChartEquiv (Coeff k) t).toRingHom) span.symm))

end
end FanoThreefolds.PanelE.GenusNine.Existence
