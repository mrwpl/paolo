import FanoThreefolds.APIGenusEightConstructionUnit31
import FanoThreefolds.APIGenusEightConstructionUnit33
import FanoThreefolds.APIGenusEightConstructionUnit11
import FanoThreefolds.APIGenusEightConstructionUnit43
import FanoThreefolds.PanelGIntersectionRestriction
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

/-! Degree of the literal Plücker scheme. Intersecting with a regular hyperplane
preserves its top degree. To evaluate it we exhibit an eight-cut section, prove
that the pivot chart covers it, and identify its coordinate algebra over k. -/
open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
open Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff ambientInv polInv MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {Z : Scheme.{u}}
noncomputable abbrev power (j : Z ⟶ Plane k) [IsClosedImmersion j] (d : ℕ) (hd : topologicalKrullDim Z ≤ d) := intersectionNumber k (projToSpecCoeff k 14) j d hd (fun _ => twistingSheaf (polyGrading k 14) 1)
noncomputable abbrev ambientDegree (k : Type u) [Field k] [CharZero k] := power (grassmannIdeal k).subschemeι 8 (ambient_dimension k).le

private theorem power_step (j : Z ⟶ Plane k) [IsClosedImmersion j] [IsIntegral Z] (l : Lin k) (d : ℕ) [Nonempty (stepIdeal j l).subscheme] [SmoothOfRelativeDimension (d+1) (j ≫ projToSpecCoeff k 14)] [SmoothOfRelativeDimension d ((stepIdeal j l).subschemeι ≫ j ≫ projToSpecCoeff k 14)] (hp : topologicalKrullDim Z ≤ (d+1 : ℕ)) (hc : topologicalKrullDim (stepIdeal j l).subscheme ≤ d) : power ((stepIdeal j l).subschemeι ≫ j) d hc = power j (d+1) hp := by
  let D := stepIdeal j l
  letI : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property (pol j 1) := polInv j 1
  have reg := stepSection_regular j l (step_dimension_ne j l d)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := by
    rw [show D = _ from (stepSection_cut j l).symm]
    exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).2 reg
  let e := invertibleSheafIsoZeroSchemeOfIsRegularSection (pol j 1) (stepSection j l) reg ≪≫ eqToIso (congrArg Stacks.Divisors.divisorSheaf (stepSection_cut j l))
  exact (intersectionNumber_eq_of_isEffectiveCartierDivisor k (projToSpecCoeff k 14) j d hp (fun _ => twistingSheaf (polyGrading k 14) 1) D hc e).symm

variable [CharZero k]
theorem flag_power {n : ℕ} {j : Z ⟶ Plane k} (f : sectionFlag j n) (bound : n ≤ 8) (ne : Nonempty Z) : ∃ h : topologicalKrullDim Z ≤ (8-n : ℕ), @power k _ Z j f.closed (8-n) h = ambientDegree k := by
  let P {Y : Scheme.{u}} (i : Y ⟶ Plane k) (d : ℕ) := (0 < d → IsIntegral Y) ∧ ∃ (c : IsClosedImmersion i) (h : topologicalKrullDim Y ≤ d), @power k _ Y i c d h = ambientDegree k
  have go := f.ascend (ambient_smoothDim k) 0 (@P) ⟨fun _ => ambient_integral k,inferInstance,(ambient_dimension k).le,rfl⟩ (by
    intro Y i hi hy l hc d _ sm sc prev
    letI : IsIntegral Y := prev.1 (Nat.succ_pos d)
    letI : Nonempty (stepIdeal i l).subscheme := hc
    letI : SmoothOfRelativeDimension d ((stepIdeal i l).subschemeι ≫ i ≫ projToSpecCoeff k 14) := sc
    obtain ⟨_,hd,eqn⟩ := prev.2
    have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d ((stepIdeal i l).subschemeι ≫ i ≫ projToSpecCoeff k 14)
    refine ⟨fun h => step_integral i l d h,inferInstance,dim.le,?_⟩
    exact (power_step i l d hd dim.le).trans eqn) (by omega) ne
  obtain ⟨_,h,eqn⟩ := go.2
  exact ⟨h,eqn⟩

theorem regular_power [IsAlgClosed k] {n d : ℕ} (L : Fin n → Lin k) (size : d+n=8) (j : Z ⟶ Plane k) [IsClosedImmersion j] (ker : j.ker = cutIdeal L) (sm : Smooth (j ≫ projToSpecCoeff k 14)) (dim : topologicalKrullDim Z = d) : power j d dim.le = ambientDegree k := by
  have ne : Nonempty Z := not_isEmpty_iff.mp (fun h => by have b := (topologicalKrullDim_eq_bot_iff_isEmpty Z).2 h; rw [dim] at b; exact WithBot.coe_ne_bot b)
  obtain ⟨Y,i,flag,ki⟩ := flag_of_regular L (chartRegular_of_expected j L ker size sm dim.le)
  letI := flag.closed
  let e := sameImageIso j i (ki.trans ker.symm)
  have tr : e.hom ≫ i = j := sameImageIso_fac j i _
  have eqn := flag_power flag (by omega) (ne.map e.hom.base)
  rw [show 8-n=d by omega] at eqn
  obtain ⟨h,eqn⟩ := eqn
  exact (PanelG.RegularCut.intersectionNumber_of_iso_over (projToSpecCoeff k 14) i e j tr d h dim.le _).trans eqn
end FanoThreefolds.PanelE.API20261208.GenusEight.Frame

namespace FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
open GenusEight.Frame MvPolynomial TopologicalSpace Stacks.ProjectiveChart
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable (k : Type u) [Field k]
def coord (i : Fin 15) : Lin k := ⟨X i,isHomogeneous_X k i⟩
def forms : Fin 8 → Lin k := let p := coord k; ![p 1,p 2+p 5,p 3+p 6,p 4+p 7+p 9,p 8+p 10,p 11+p 12,p 13-p 0,p 14]
abbrev slice := cutIdeal (forms k)
abbrev emb := (slice k).subschemeι
variable {k}
theorem map_forms {R : Type*} [CommRing R] (f : MvPolynomial (Fin 15) k →+* R) (i : Fin 8) : f (forms k i).val = cuts (fun a => f (X a)) i := by
  fin_cases i <;> first | rfl | exact map_add f _ _ | exact map_sub f _ _ | exact (map_add f _ _).trans (congrArg (· + _) (map_add f _ _))

theorem infinity {R : Type*} [CommRing R] [IsDomain R] (p : Fin 15 → R) (a : p 0 = 0) (h : ∀ i, cuts p i = 0) (q : ∀ i, fifteen p i = 0) (i : Fin 15) : p i = 0 := by
  rw [fifteen_eq_values] at q; exact tuple_at_infinity p a h q i

variable (k)
theorem chart_top : subschemeChart (emb k) 0 = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  let x := emb k z
  let P := x.asHomogeneousIdeal.toIdeal
  letI : P.IsPrime := x.isPrime
  let φ := Ideal.Quotient.mk P
  have onSlice : x ∈ (slice k).support := (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι _) x).mp ⟨z,rfl⟩
  have val {d} (F : polyGrading k 14 d) (le : formIdeal k d F ≤ slice k) : φ F.val = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Classical.not_not.mp ((form_mem_support F x).mp (Scheme.IdealSheafData.support_antitone le onSlice))
  have q (i : Fin 15) := val (pluckerQuadrics k i) ((le_iSup (fun i => formIdeal k 2 (pluckerQuadrics k i)) i).trans le_sup_left)
  have h (i : Fin 8) := val (forms k i) ((le_iSup (fun i => formIdeal k 1 (forms k i)) i).trans le_sup_right)
  change X (0 : Fin 15) ∉ x.asHomogeneousIdeal
  intro hx
  have all := infinity (fun i => φ (X i)) (Ideal.Quotient.eq_zero_iff_mem.mpr hx) (fun i => (map_forms φ i).symm.trans (h i)) (fun i => (eval_quadric φ i).symm.trans (q i))
  have cover : IsOpenCover (fun i : Fin 15 => Proj.basicOpen (polyGrading k 14) (X i)) := iSup_basicOpen_X_eq_top k 14
  obtain ⟨t,ht⟩ := cover.exists_mem x
  exact ht (Ideal.Quotient.eq_zero_iff_mem.mp (all t))

abbrev Aff := MvPolynomial (Fin 14) k
abbrev δ := dehomCoeff k (0 : Fin 15)
def polynomials : Fin 15 ⊕ Fin 8 → Aff k := Sum.elim (fun i => δ k (pluckerQuadrics k i).val) (fun i => δ k (forms k i).val)
abbrev J := Ideal.span (Set.range (polynomials k))
abbrev Q := Aff k ⧸ J k
abbrev π := Ideal.Quotient.mk (J k)
variable {k} {S : Type*} [CommRing S]
def coords (g : Aff k →+* S) (i : Fin 15) := (g.comp (δ k)) (X i)
@[simp] theorem coords_zero (g : Aff k →+* S) : coords g 0 = 1 := by simp [coords,δ,dehomCoeff_X_self]
@[simp] theorem coords_succ (g : Aff k →+* S) (i : Fin 14) : coords g i.succ = g (X i) := by
  change g (δ k (X ((0 : Fin 15).succAbove i))) = _
  rw [dehomCoeff_X_succAbove]

theorem ker_criterion (g : Aff k →+* S) : J k ≤ RingHom.ker g ↔ (∀ i, fifteen (coords g) i = 0) ∧ (∀ i, cuts (coords g) i = 0) := by
  rw [Ideal.span_le,Set.range_subset_iff]
  have qq (i : Fin 15) : g (polynomials k (.inl i)) = fifteen (coords g) i := eval_quadric (g.comp (δ k)) i
  have ll (i : Fin 8) : g (polynomials k (.inr i)) = cuts (coords g) i := map_forms (g.comp (δ k)) i
  constructor
  · intro h; exact ⟨fun i => (qq i).symm.trans (RingHom.mem_ker.mp (h (.inl i))),fun i => (ll i).symm.trans (RingHom.mem_ker.mp (h (.inr i)))⟩
  · rintro ⟨h₁,h₂⟩ (i|j); exacts [RingHom.mem_ker.mpr ((qq i).trans (h₁ i)),RingHom.mem_ker.mpr ((ll j).trans (h₂ j))]

variable (k)
def qpts := coords (π k)
theorem qpts_spec : points (recover (qpts k)) = qpts k ∧ TestSlice.equation (recover (qpts k))=0 := by
  have h := (ker_criterion (π k)).1 (by rw [Ideal.mk_ker])
  exact points_recover _ (coords_zero _) h.1 h.2

def substRoot : Aff k →ₐ[k] B k := aeval (fun i => points (root k) i.succ)
theorem coords_substRoot : coords (substRoot k).toRingHom = points (root k) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · rw [coords_zero,points_base]
  · rw [coords_succ]; exact aeval_X _ _

def forward : Q k →ₐ[k] B k := Ideal.Quotient.liftₐ (J k) (substRoot k) (by
  intro p hp
  apply RingHom.mem_ker.mp
  apply (ker_criterion _).2 _ hp
  rw [coords_substRoot]; exact ⟨points_quads _,points_cuts (root_eqn k)⟩)

theorem forward_coord (i : Fin 15) : forward k (qpts k i) = points (root k) i := congrFun (coords_substRoot k) i

def backward : B k →ₐ[k] Q k := AdjoinRoot.liftAlgHom (poly k) (Algebra.ofId k _) (recover (qpts k)) ((eval_poly k _).trans (qpts_spec k).2)
theorem backward_root : backward k (root k) = recover (qpts k) := AdjoinRoot.liftAlgHom_root _ _ _ _

def quotientEquiv : Q k ≃ₐ[k] B k := AlgEquiv.ofAlgHom (forward k) (backward k) (by
  apply AdjoinRoot.algHom_ext
  change forward k (backward k (root k)) = root k
  rw [backward_root]; change (forward k).toRingHom (recover _) = _
  rw [recover_map,show (fun i => (forward k).toRingHom (qpts k i)) = points (root k) from funext (forward_coord k),recover_points (root_eqn k)]) (by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext; intro i
  change backward k (forward k (π k (X i))) = π k (X i)
  have hs : qpts k i.succ = π k (X i) := coords_succ _ _
  rw [←hs,forward_coord]; change (backward k).toRingHom (points _ _) = _
  rw [points_map,show (backward k).toRingHom (root k) = _ from backward_root k,(qpts_spec k).1])

theorem chartKer : RingHom.ker (chartPresentation (emb k) 0) = J k := by
  let d : Fin 15 ⊕ Fin 8 → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
  let F : ∀ i, polyGrading k 14 (d i) := fun i => match i with
    | .inl a => pluckerQuadrics k a
    | .inr b => forms k b
  have h : (emb k).ker = ⨆ i, formIdeal k (d i) (F i) := by rw [Scheme.IdealSheafData.ker_subschemeι,iSup_sum]; rfl
  rw [family_kernel (emb k) d F h]
  apply congrArg Ideal.span; apply congrArg Set.range
  funext i; cases i <;> rfl

attribute [local instance] ambientInv Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
abbrev Z := (slice k).subscheme
abbrev base := emb k ≫ projToSpecCoeff k 14
abbrev baseRing := (Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop

def chartRingEquiv : Q k ≃+* Γ(Z k,subschemeChart (emb k) 0) :=
  (Ideal.quotEquivOfEq (chartKer k).symm).trans
     (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective _ 0))

theorem chartRing_scalar (a : k) : chartRingEquiv k (algebraMap k (Q k) a) = ((base k).appLE ⊤ (subschemeChart (emb k) 0) le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) := chartPresentation_C (emb k) 0 a

theorem globalPresentation : ∃ E : B k ≃+* Γ(Z k,⊤), ∀ a, E (algebraMap k (B k) a) = (baseRing k).hom a := by
  let U := subschemeChart (emb k) 0
  have chart : ∃ E : B k ≃+* Γ(Z k,U), ∀ a : k, E (algebraMap k (B k) a) = ((base k).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) := by
    refine ⟨(quotientEquiv k).symm.toRingEquiv.trans (chartRingEquiv k),fun a => ?_⟩
    change chartRingEquiv k ((quotientEquiv k).symm (algebraMap k (B k) a)) = _
    rw [AlgEquiv.commutes]; exact chartRing_scalar k a
  rw [show U=⊤ from chart_top k] at chart
  obtain ⟨E,comp⟩ := chart
  have top : (base k).appLE ⊤ ⊤ le_top = (base k).appTop := (base k).appLE_eq_app
  exact ⟨E,fun a => (comp a).trans (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom top) _)⟩

theorem spectrum_over : ∃ e : Z k ≅ Spec (.of (B k)), e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (B k))) = base k := by
  have hA := isAffineOpen_subschemeChart (emb k) 0
  rw [chart_top k] at hA
  letI : IsAffine ((⊤ : (Z k).Opens).toScheme) := hA
  letI : IsAffine (Z k) := IsAffine.of_isIso (Z k).topIso.inv
  obtain ⟨E,comp⟩ := globalPresentation k
  let c := CommRingCat.ofHom (algebraMap k (B k))
  let e := E.toCommRingCatIso
  have tr : c ≫ e.hom = (Scheme.ΓSpecIso (.of k)).inv ≫ (base k).appTop := by ext a; exact comp a
  refine ⟨(Z k).isoSpec ≪≫ Scheme.Spec.mapIso e.op,?_⟩
  change ((Z k).toSpecΓ ≫ Spec.map e.hom) ≫ Spec.map c = base k
  rw [Category.assoc,←Spec.map_comp,tr,Spec.map_comp,←Category.assoc,←Scheme.toSpecΓ_naturality,Category.assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

variable [CharZero k]
theorem geometry : Smooth (base k) ∧ topologicalKrullDim (Z k) = (0 : ℕ) := by
  obtain ⟨e,tr⟩ := spectrum_over k
  let c := Spec.map (CommRingCat.ofHom (algebraMap k (B k)))
  letI : Etale c := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr (etale_B k))
  letI : Etale (base k) := tr ▸ (inferInstance : Etale (e.hom ≫ c))
  haveI : Nontrivial (B k) := by
    by_contra! hs
    have := Module.finrank_zero_of_subsingleton (R := k) (M := B k)
    rw [rank_B k] at this; contradiction
  letI : Nonempty (Z k) := (inferInstance : Nonempty (Spec (.of (B k)))).map e.inv.base
  exact ⟨inferInstance,topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 0 (base k)⟩

theorem degree_zero (hd : topologicalKrullDim (Z k) ≤ (0 : ℕ)) : power (emb k) 0 hd = 14 := by
  refine (intersectionNumber_zero_eq_finrank_globalSections k (projToSpecCoeff k 14) (emb k) hd
    (fun _ => ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 14) 1)).trans ?_
  letI : Algebra k Γ(Z k,⊤) := (baseRing k).hom.toAlgebra
  change (Module.finrank k Γ(Z k,⊤) : ℤ) = 14
  obtain ⟨E,h⟩ := globalPresentation k
  let e : B k ≃ₐ[k] Γ(Z k,⊤) := { __ := E, commutes' := h }
  exact_mod_cast e.toLinearEquiv.finrank_eq.symm.trans (rank_B k)

variable [IsAlgClosed k]
theorem ambient_degree_fourteen : ambientDegree k = 14 := by
  obtain ⟨sm,dim⟩ := geometry k
  exact (regular_power (forms k) (d := 0) rfl (emb k) (Scheme.IdealSheafData.ker_subschemeι _) sm dim).symm.trans (degree_zero k dim.le)
end
end FanoThreefolds.PanelE.API20261208.GenusEight.TestSlice
