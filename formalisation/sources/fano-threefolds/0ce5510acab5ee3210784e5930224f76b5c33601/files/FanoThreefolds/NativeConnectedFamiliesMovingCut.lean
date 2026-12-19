import FanoThreefolds.NativeConnectedFamiliesTarget
import FanoThreefolds.NativeGenusSevenExistenceProof
import FanoThreefolds.NativeGenusNineConstructionPresentation
import FanoThreefolds.ClaudeGenusEightExistenceUnit10
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial Stacks.ProjectiveChart
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport polyGradedMap
  irrelevant_le_map_polyGradedMap)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Ring (comap_iSup closed_square)
open FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
  (QRing jacobian std_of_jacobian smoothRel_of_appLE span_jacobian_eq_top exists_jacobian_notMem)
open FanoThreefolds.PanelE.GenusSeven.Existence
  (exists_chart_basicOpen_of_avoiding_primes pivotKernel_of_sup quotientKernel_of_rows)
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full full_of_affine_expected)
open FanoThreefolds.PanelE.GenusSeven.Existence.PolynomialExtension
  (extend extend_surjective ker_extend extend_C map_extend_specialize)
namespace MovingCut
noncomputable section

variable {n m : ℕ} {J : Type}
abbrev Ambient (R : Type u) [CommRing R] (n : ℕ) := AlgebraicGeometry.Proj (polyGrading R n)
private theorem ringLine (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    Stacks.Ample.IsInvertibleModule (Ambient R n) (twistingSheaf (polyGrading R n) d) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R n) d
attribute [local instance] ringLine

variable {R T : Type u} [CommRing R] [CommRing T]

def equation {d : ℕ} (P : polyGrading R n d) : (Ambient R n).IdealSheafData :=
  zeroScheme _ (twistingSheaf (polyGrading R n) (d : ℤ)) (degreeSection (polyGrading R n) d P)

theorem equation_comap (h : R →+* T) {d : ℕ} (P : polyGrading R n d) (Q : polyGrading T n d)
    (eqn : MvPolynomial.map h P.val = Q.val) :
    (equation P).comap (projModelMap n h) = equation Q := by
  let f := projModelMap n h
  let L : (Ambient R n).Modules := twistingSheaf (polyGrading R n) (d : ℤ)
  let M : (Ambient T n).Modules := twistingSheaf (polyGrading T n) (d : ℤ)
  let e : (Scheme.Modules.pullback f).obj L ≅ M := projModelTwistTransport n h d
  let z := degreeSection (polyGrading R n) d P
  letI : Stacks.Ample.IsInvertibleModule (Ambient T n) ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) = degreeSection (polyGrading T n) d Q := by
    refine (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L,⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans ?_
    exact (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection n h d P).trans
      (congrArg (degreeSection (polyGrading T n) d) (Subtype.ext eqn))
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(M,⊤) => zeroScheme (Ambient T n) M w) transport))


def mapForm (h : R →+* T) {d : ℕ} (P : polyGrading R n d) : polyGrading T n d :=
  ⟨MvPolynomial.map h P.val,(MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 P.property).map h)⟩

abbrev Quadrics (S : Type u) [CommRing S] (n : ℕ) (J : Type) := J → polyGrading S n 2
abbrev Forms (S : Type u) [CommRing S] (n : ℕ) (d : Fin m → ℕ) :=
  ∀ i : Fin m, polyGrading S n (d i)
variable {d : Fin m → ℕ}

def fixedIdeal (A : Quadrics R n J) : (Ambient R n).IdealSheafData := ⨆ i, equation (A i)
def cut (A : Quadrics R n J) (F : Forms R n d) : (Ambient R n).IdealSheafData :=
  fixedIdeal A ⊔ ⨆ i, equation (F i)
abbrev project (A : Quadrics R n J) (F : Forms R n d) :=
  (cut A F).subschemeι ≫ projToSpecCoeff R n
abbrev specPoint (h : R →+* T) := Spec.map (CommRingCat.ofHom h)

theorem proper (A : Quadrics R n J) (F : Forms R n d) : IsProper (project A F) := by
  letI := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff R n
  dsimp only [project]
  infer_instance

theorem presentation [IsNoetherianRing R] (A : Quadrics R n J) (F : Forms R n d) :
    LocallyOfFinitePresentation (project A F) := by
  letI : Smooth (projToSpecCoeff R n) := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff R n
  letI : IsLocallyNoetherian (Ambient R n) := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff R n)
  dsimp only [project]
  infer_instance

abbrev pivot (S : Type u) [CommRing S] (t : Fin (n+1)) : (Ambient S n).affineOpens :=
  ⟨Proj.basicOpen (polyGrading S n) (X t),isAffineOpen_basicOpen_X (R := S) t⟩

theorem local_equation {a : ℕ} (P : polyGrading R n a) (t : Fin (n+1)) :
    (equation P).ideal (pivot R t) = Ideal.span {sectionsChartEquiv R t (dehomCoeff R t P.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (equation P), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme R P _ (Scheme.IdealSheafData.ker_subschemeι _) t

theorem local_forms {ι : Type} (degrees : ι → ℕ)
    (a : ∀ i, polyGrading R n (degrees i)) (t : Fin (n+1)) :
    (⨆ i, equation (a i)).ideal (pivot R t) =
      (Ideal.span (Set.range fun i => dehomCoeff R t (a i).val)).map (sectionsChartEquiv R t).toRingHom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup, Ideal.map_iSup]
  exact iSup_congr (fun i => by rw [Ideal.map_span, Set.image_singleton, local_equation] <;> rfl)

theorem dehom_map (h : R →+* T) (t : Fin (n+1)) (p : MvPolynomial (Fin (n+1)) R) :
    MvPolynomial.map h (dehomCoeff R t p) = dehomCoeff T t (MvPolynomial.map h p) := by
  have eqn : (MvPolynomial.map h).comp (dehomCoeff R t) = (dehomCoeff T t).comp (MvPolynomial.map h) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [dehomCoeff_eq_aeval]
    · intro j; cases e : finSuccEquiv' t j <;> simp [dehomCoeff_eq_aeval, e]
  exact RingHom.congr_fun eqn p

abbrev relations (A : Quadrics R n J) (t : Fin (n+1)) :=
  Ideal.span (Set.range fun i => dehomCoeff R t (A i).val)
abbrev affineForms (F : Forms R n d) (t : Fin (n+1)) :=
  fun i => dehomCoeff R t (F i).val

theorem fixed_kernel (A : Quadrics R n J) (t : Fin (n+1)) :
    RingHom.ker (chartPresentation (fixedIdeal A).subschemeι t) = relations A t := by
  let U := pivot R t
  let e := sectionsChartEquiv R t
  change RingHom.ker (((fixedIdeal A).subschemeι.app U.1).hom.comp e.toRingHom) = _
  rw [← RingHom.comap_ker,(fixedIdeal A).ker_subschemeι_app U]
  have he : (fixedIdeal A).ideal U = (relations A t).map e.toRingHom :=
    local_forms (fun _ : J => 2) A t
  rw [he]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective

theorem cut_kernel (A : Quadrics R n J) (F : Forms R n d) (t : Fin (n+1)) :
    RingHom.ker (chartPresentation (cut A F).subschemeι t) =
      relations A t ⊔ Ideal.span (Set.range (affineForms F t)) := by
  let D := fixedIdeal A
  let E := ⨆ i, equation (F i)
  let e := sectionsChartEquiv R t
  let U := pivot R t
  change RingHom.ker (((D ⊔ E).subschemeι.app U.1).hom.comp e.toRingHom) = _
  exact pivotKernel_of_sup U e D E (relations A t) (Ideal.span (Set.range (affineForms F t)))
    (local_forms (fun _ : J => 2) A t) (local_forms d F t)

variable {σ : Type u}

abbrev restricted (F : Forms R n d) (t : Fin (n+1))
    (φ : MvPolynomial (Fin n) R →+* MvPolynomial σ R) :=
  fun i => φ (affineForms F t i)

theorem chart (A : Quadrics R n J) (F : Forms R n d) (t : Fin (n+1))
    (φ : MvPolynomial (Fin n) R →+* MvPolynomial σ R)
    (onto : Function.Surjective φ) (scalars : ∀ r, φ (C r) = C r)
    (ker : RingHom.ker φ = relations A t) :
    ∃ e : QRing (restricted F t φ) ≃+* Γ((cut A F).subscheme,subschemeChart (cut A F).subschemeι t),
      ((project A F).appLE ⊤ (subschemeChart (cut A F).subschemeι t) le_top).hom.comp
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom =
      e.toRingHom.comp (algebraMap R (QRing (restricted F t φ))) := by
  let I := Ideal.span (Set.range (restricted F t φ))
  let f := (Ideal.Quotient.mk I).comp φ
  let j := (cut A F).subschemeι
  have same : RingHom.ker f = RingHom.ker (chartPresentation (cut A F).subschemeι t) := by
    rw [cut_kernel A F t,← ker]
    exact quotientKernel_of_rows φ onto (affineForms F t)
  obtain ⟨e,agree⟩ := PanelE.GenusNine.exists_presentation_equiv f (chartPresentation j t)
    (Ideal.Quotient.mk_surjective.comp onto) (chartPresentation_surjective _ _) same
  refine ⟨e,RingHom.ext fun r => ?_⟩
  have pin : f (C r) = algebraMap R (QRing (restricted F t φ)) r :=
    congrArg (Ideal.Quotient.mk I) (scalars r)
  exact (chartPresentation_C j t r).symm.trans ((agree (C r)).symm.trans (congrArg e pin))

theorem smooth_minor {R σ : Type u} [CommRing R] [Finite σ] {m : ℕ} (count : Nat.card σ = 3 + m)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (V : X.Opens) (hV : IsAffineOpen V)
    (r : Fin m → MvPolynomial σ R) (α : QRing r ≃+* Γ(X,V))
    (comp : (f.appLE ⊤ V le_top).hom.comp
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom =
      α.toRingHom.comp (algebraMap R (QRing r))) (e : Fin m ↪ σ) :
    SmoothOfRelativeDimension 3 ((X.basicOpen (α (jacobian r e))).ι ≫ f) := by
  let s : Γ(X,V) := α (jacobian r e)
  let T := Γ(X,X.basicOpen s)
  haveI : IsLocalization.Away s T := hV.isLocalization_basicOpen s
  let E : Γ(X,V) ≃+* QRing r := α.symm
  have loc := IsLocalization.isLocalization_of_base_ringEquiv
    (R := Γ(X,V)) (P := QRing r) (Submonoid.powers s) T E
  letI : Algebra (QRing r) T := ((algebraMap Γ(X,V) T).comp E.symm.toRingHom).toAlgebra
  haveI : IsLocalization.Away (jacobian r e) T := by
    have pow : (Submonoid.powers s).map E = Submonoid.powers (jacobian r e) :=
      (Submonoid.map_powers _ _).trans (congrArg Submonoid.powers (α.symm_apply_apply _))
    rw [pow] at loc
    exact loc
  have std := std_of_jacobian r e T
  rw [count,Nat.add_sub_cancel] at std
  let ε : R ≃+* Γ(Spec (.of R),⊤) := (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have factor : f.appLE ⊤ V le_top ≫ X.presheaf.map (homOfLE (X.basicOpen_le s)).op =
      f.appLE ⊤ (X.basicOpen s) le_top := Scheme.Hom.appLE_map _ _ _
  have quotientSmooth := RingHom.locally_of (R := R) (S := T)
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3)) _ std
  have localSmooth : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 3)
      ((f.appLE ⊤ (X.basicOpen s) le_top).hom.comp ε.toRingHom) := by
    dsimp only [ε]
    rw [← factor,CommRingCat.hom_comp,RingHom.comp_assoc,comp,← RingHom.comp_assoc]
    exact quotientSmooth
  have iso := RingHom.locally_respectsIso (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  have back := iso.2 _ ε.symm localSmooth
  rw [RingHom.comp_assoc,show ε.toRingHom.comp ε.symm.toRingHom = RingHom.id _ from
    RingHom.ext ε.apply_symm_apply,RingHom.comp_id] at back
  exact smoothRel_of_appLE f (X.basicOpen s) (hV.basicOpen s) 3 back

variable {k : Type u} [Field k] {ι : Type}
abbrev liftQuadrics (ι : Type) (A : Quadrics k n J) : Quadrics (MvPolynomial ι k) n J :=
  fun j => mapForm C (A j)

theorem lift_relations (A : Quadrics k n J) (t : Fin (n+1)) :
    (relations A t).map (MvPolynomial.map (C : k →+* MvPolynomial ι k)) =
      relations (liftQuadrics ι A) t := by
  rw [relations,Ideal.map_span,← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  exact funext fun i => dehom_map (C : k →+* MvPolynomial ι k) t (A i).val

theorem chart_full [Finite σ] (A : Quadrics k n J) (L : Forms k n d) (t : Fin (n+1))
    (φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial σ k)
    (onto : Function.Surjective φ)
    (ker : RingHom.ker φ.toRingHom = relations A t) (count : Nat.card σ = 3 + m)
    (sm : Smooth (project A L)) (dim : topologicalKrullDim (cut A L).subscheme = 3) :
    Full (restricted L t φ.toRingHom) := by
  obtain ⟨e,he⟩ := chart A L t φ.toRingHom onto (fun r => φ.commutes r) ker
  letI := sm
  exact full_of_affine_expected (project A L) _ _ e he
    (isAffineOpen_subschemeChart (cut A L).subschemeι t) count dim.le

variable (A : Quadrics k n J) (F : Forms (MvPolynomial ι k) n d)
    (h : MvPolynomial ι k →+* k) (scalar : h.comp C = RingHom.id k)
    (L : Forms k n d) (rows : ∀ i, MvPolynomial.map h (F i).val = (L i).val)

include scalar rows in
theorem specialize :
    (cut (liftQuadrics ι A) F).comap (projModelMap n h) = cut A L := by
  rw [cut,cut,Scheme.IdealSheafData.comap_sup]
  congr 1
  · rw [fixedIdeal,fixedIdeal,comap_iSup]
    apply congrArg iSup
    funext i
    apply equation_comap
    change MvPolynomial.map h (MvPolynomial.map C (A i).val) = (A i).val
    rw [MvPolynomial.map_map,scalar,MvPolynomial.map_id]
  · rw [comap_iSup]
    apply congrArg iSup
    funext i
    exact equation_comap h _ _ (rows i)

include scalar rows in
theorem fibre :
    ∃ g : (cut A L).subscheme ⟶ (cut (liftQuadrics ι A) F).subscheme,
      IsPullback g (project A L) (project (liftQuadrics ι A) F) (specPoint h) ∧
      g ≫ (cut (liftQuadrics ι A) F).subschemeι = (cut A L).subschemeι ≫ projModelMap n h := by
  obtain ⟨g,sq⟩ := closed_square _ _ _ (specialize A F h scalar L rows)
  have ambient : IsPullback (projModelMap n h) (projToSpecCoeff k n)
      (projToSpecCoeff (MvPolynomial ι k) n) (specPoint h) := by
    rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
      Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    exact (Stacks.ProjectiveCohomology.isPullback_projModelToSpec (MvPolynomial ι k) k n h).flip
  exact ⟨g,sq.paste_vert ambient,sq.w⟩

include scalar rows in
theorem chart_near [IsAlgClosed k] [Finite σ] (t : Fin (n+1))
    (φ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial σ k)
    (onto : Function.Surjective φ) (ker : RingHom.ker φ.toRingHom = relations A t)
    (count : Nat.card σ = 3 + m)
    (sm : Smooth (project A L)) (dim : topologicalKrullDim (cut A L).subscheme = 3)
    (x : (cut (liftQuadrics ι A) F).subscheme)
    (inside : x ∈ subschemeChart (cut (liftQuadrics ι A) F).subschemeι t)
    (above : project (liftQuadrics ι A) F x = specPoint h (IsLocalRing.closedPoint k)) :
    ∃ V : (cut (liftQuadrics ι A) F).subscheme.Opens, x ∈ V ∧
      SmoothOfRelativeDimension 3 (V.ι ≫ project (liftQuadrics ι A) F) := by
  let R := MvPolynomial ι k
  let ψ := extend ι φ
  let I := cut (liftQuadrics ι A) F
  let V := subschemeChart I.subschemeι t
  let f := project (liftQuadrics ι A) F
  let r := restricted F t ψ
  have ker' : RingHom.ker ψ = relations (liftQuadrics ι A) t := by
    rw [show ψ = extend ι φ from rfl,ker_extend,ker,lift_relations]
  obtain ⟨e,he⟩ := chart (liftQuadrics ι A) F t ψ (extend_surjective φ onto)
    (extend_C φ) ker'
  have specialized : (fun i => MvPolynomial.map h (r i)) = restricted L t φ.toRingHom := by
    funext i
    change MvPolynomial.map h (extend ι φ (dehomCoeff R t (F i).val)) =
      φ (dehomCoeff k t (L i).val)
    rw [map_extend_specialize φ h scalar,dehom_map,rows]
  have span : Ideal.span (Set.range (jacobian (fun i => MvPolynomial.map h (r i)))) = ⊤ := by
    rw [specialized]
    exact span_jacobian_eq_top _ (chart_full A L t φ onto ker count sm dim)
  have onto' : Function.Surjective h := fun a => ⟨C a,RingHom.congr_fun scalar a⟩
  have avoid (P : Ideal (QRing r)) (prime : P.IsPrime)
      (contains : ∀ a ∈ RingHom.ker h, algebraMap R (QRing r) a ∈ P) :
      ∃ b, jacobian r b ∉ P :=
    @exists_jacobian_notMem R k σ _ _ m h onto' r P prime contains span
  have affine : IsAffineOpen V := isAffineOpen_subschemeChart _ _
  obtain ⟨b,hb⟩ := exists_chart_basicOpen_of_avoiding_primes (A := R) (K := k)
    (B := QRing r) (X := I.subscheme) (ι := Fin m ↪ σ) f V affine e he h
    (IsLocalRing.closedPoint k) (jacobian r) avoid x inside above
  exact ⟨_,hb,smooth_minor count f V affine r e he b⟩

include scalar rows in
/-- Smoothness on the original threefold gives full rank on each affine
cell. Extending the cell parametrization in the independent coefficients
then yields a relative smooth neighbourhood at every point over the tuple. -/
theorem near [IsAlgClosed k] {β : Type} (t : β → Fin (n+1)) (vars : β → Type u)
    (fin : ∀ b, Finite (vars b))
    (φ : ∀ b, MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (vars b) k)
    (onto : ∀ b, Function.Surjective (φ b))
    (ker : ∀ b, RingHom.ker (φ b).toRingHom = relations A (t b))
    (count : ∀ b, Nat.card (vars b) = 3 + m)
    (cover : (⨆ b, subschemeChart (cut A L).subschemeι (t b)) = ⊤)
    (sm : Smooth (project A L)) (dim : topologicalKrullDim (cut A L).subscheme = 3)
    (x : (cut (liftQuadrics ι A) F).subscheme)
    (above : project (liftQuadrics ι A) F x = specPoint h (IsLocalRing.closedPoint k)) :
    ∃ V : (cut (liftQuadrics ι A) F).subscheme.Opens, x ∈ V ∧
      SmoothOfRelativeDimension 3 (V.ι ≫ project (liftQuadrics ι A) F) := by
  obtain ⟨g,sq,tri⟩ := fibre A F h scalar L rows
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq x (IsLocalRing.closedPoint k) above
  obtain ⟨b,hb⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover.ge (show z ∈ ⊤ from trivial))
  letI := fin b
  refine chart_near A F h scalar L rows (t b) (φ b) (onto b) (ker b) (count b) sm dim x ?_ above
  let U := Proj.basicOpen (polyGrading (MvPolynomial ι k) n) (X (t b))
  have pre : projModelMap n h ⁻¹ᵁ U = Proj.basicOpen (polyGrading k n) (X (t b)) :=
    (Proj.map_preimage_basicOpen (polyGradedMap (Fin (n+1)) h)
      (irrelevant_le_map_polyGradedMap (Fin (n+1)) h) (X (t b))).trans
      (congrArg (Proj.basicOpen (polyGrading k n)) (MvPolynomial.map_X h (t b)))
  rw [← hz]
  change z ∈ (g ≫ (cut (liftQuadrics ι A) F).subschemeι) ⁻¹ᵁ U
  rw [tri,Scheme.Hom.comp_preimage,pre]
  exact hb

end
end MovingCut
end FanoThreefolds.PanelF.ConnectedFamilies
