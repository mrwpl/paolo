import FanoThreefolds.NativeGenusTwelveRecognitionGlobalScale
import FanoThreefolds.NativeGenusTwelveRecognitionMarkedImage
import FanoThreefolds.NativeGenusTwelveExistenceFamilyOpen

/-! A nonzero marked Jacobian value propagates over the entire source.
The conclusion concerns all scheme points, without changing the field. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus (goodOpen mem_goodOpen)
open FanoThreefolds.PanelE.GenusSeven.Existence (mem_chart_basicOpen_iff)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
noncomputable section
open GenusTwelve (Column ChartVars Net mapNet universalFrame)
open GenusTwelve.Family (total embed project minorOpen smooth_minor)
open Augmented Pivot
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem nonzero_of_span {R K I : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (x : I → R) (span : Submodule.span R (Set.range x) = ⊤) :
    ∃ i, φ (x i) ≠ 0 := by
  by_contra! h
  have eq : (1 : K) = 0 := by
    refine scalar_ext (φ ∘ x) (Volume.span_map φ x span) ?_
    intro i
    rw [Function.comp_apply,h,mul_zero,mul_zero]
  exact one_ne_zero eq

private theorem global_unit {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} [IsIntegral Y] (s : Y ⟶ Spec (.of k)) [IsProper s]
    (a : Γ(Y,⊤)) (ha : a ≠ 0) : IsUnit a := by
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop
  letI : IsIso f := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k s
  have sur : Function.Surjective f.hom := (ConcreteCategory.bijective_of_isIso f).2
  obtain ⟨c,hc⟩ := sur a
  have nz : (c : k) ≠ 0 := fun h => ha (hc.symm.trans ((congrArg f.hom h).trans (map_zero _)))
  exact hc ▸ (isUnit_iff_ne_zero.mpr nz).map f.hom

variable {k : Type u} [Field k] {Y : Scheme.{u}} (B : Net k) (g : Y ⟶ total B)
variable [IsClosedImmersion g] (e : trivialization B g)

abbrev weight (q : Column) (v : Three → Slots) :=
  localForm B g e q (dx B g (frame B g q) ∘ v)

private theorem test_value (q : Column) (a : Γ(Y,cell B g q)) (va : Valid B g e q a)
    {K : Type v} [Field K] (φ : Γ(Y,cell B g q) →+* K) (v : Three → Slots) :
    let ψ := φ.comp (polynomialMap B g q)
    delta indexOrder (system (mapNet (ψ.comp MvPolynomial.C) B)
      ((universalFrame k q).map ψ) q) (tests K v) =
      φ a * φ (weight B g e q v) := by
  have h := congrArg φ (va v)
  rw [delta_map,system_map,tests_map,map_mul] at h
  exact h

theorem test_iff (q : Column) (a : Γ(Y,cell B g q)) (va : Valid B g e q a)
    {K : Type v} [Field K] (φ : Γ(Y,cell B g q) →+* K) :
    φ a ≠ 0 ↔ ∃ m : Fin 9 ↪ ChartVars.{u} q,
      (φ.comp (polynomialMap B g q)) (rawMinor B q m) ≠ 0 := by
  let ψ := φ.comp (polynomialMap B g q)
  constructor
  · intro hn
    obtain ⟨v,hv⟩ := nonzero_of_span φ (weight B g e q) (generators B g e q)
    apply minor_of_delta B q ψ (tests K v)
    exact (test_value B g e q a va φ v).trans_ne (mul_ne_zero hn hv)
  · rintro ⟨m,hm⟩ h
    obtain ⟨v,hv⟩ := delta_of_minor B q ψ m hm
    exact hv ((test_value B g e q a va φ v).trans
      ((congrArg (· * φ (weight B g e q v)) h).trans (zero_mul _)))

theorem minor_preimage (q : Column) (m : Fin 9 ↪ ChartVars.{u} q) :
    g ⁻¹ᵁ minorOpen B q m = Y.basicOpen (polynomialMap B g q (rawMinor B q m)) := by
  unfold minorOpen
  exact Scheme.preimage_basicOpen g _

theorem factor_open (q : Column) (a : Γ(Y,cell B g q)) (va : Valid B g e q a)
    (y : cell B g q) :
    y.val ∈ Y.basicOpen a ↔ ∃ m, g y.val ∈ minorOpen B q m := by
  let A := affine B g q
  let P := A.primeIdealOf y
  let K := P.asIdeal.ResidueField
  let φ := algebraMap Γ(Y,cell B g q) K
  have point (b : Γ(Y,cell B g q)) : y.val ∈ Y.basicOpen b ↔ φ b ≠ 0 := by
    have kill : φ b = 0 ↔ b ∈ P.asIdeal := Ideal.algebraMap_residueField_eq_zero
    exact (mem_chart_basicOpen_iff A y b).trans (not_congr kill).symm
  rw [point,test_iff B g e q a va φ]
  apply exists_congr
  intro m
  rw [← g.mem_preimage,minor_preimage]
  exact (point _).symm

include e in
theorem propagates [IsAlgClosed k] [IsIntegral Y] [IsProper (base B g)]
    (q : Column) (m : Fin 9 ↪ ChartVars.{u} q)
    (hit : g (genericPoint Y) ∈ minorOpen B q m) :
    Set.range g ⊆ (goodOpen (project B) 3 : Set (total B)) := by
  obtain ⟨a,fac⟩ := global_factor B g e
  have hy : genericPoint Y ∈ cell B g q := by
    have h := g.mem_preimage.mpr hit
    rw [minor_preimage] at h
    exact Y.basicOpen_le _ h
  have nz : a ≠ 0 := by
    intro z
    have h := (factor_open B g e q _ (fac q) ⟨genericPoint Y,hy⟩).mpr ⟨m,hit⟩
    rw [z,map_zero,Scheme.basicOpen_zero] at h
    exact h
  have unit := global_unit (base B g) a nz
  rintro _ ⟨y,rfl⟩
  have inCover : y ∈ ⨆ r, cell B g r :=
    (GenusTwelve.chart_cover (ambient B g)).ge (show y ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨r,hr⟩ := Opens.mem_iSup.mp inCover
  have act : y ∈ Y.basicOpen (fromTop B g r a) := by
    let A := affine B g r
    let z : cell B g r := ⟨y,hr⟩
    apply (mem_chart_basicOpen_iff A z _).mpr
    exact (A.primeIdealOf z).asIdeal.notMem_of_isUnit (unit.map (fromTop B g r))
  obtain ⟨j,hj⟩ := (factor_open B g e r _ (fac r) ⟨y,hr⟩).mp act
  exact mem_goodOpen (project B) 3 (smooth_minor B r j) hj

include e in
theorem smooth_along [IsAlgClosed k] [IsIntegral Y] [IsProper (base B g)]
    (mark : Ordered.ThroughInitial (ambient B g)) (reg : Ordered.RegularInitial B) :
    Set.range g ⊆ (goodOpen (project B) 3 : Set (total B)) := by
  letI : IsClosedImmersion (g ≫ embed B) :=
    inferInstanceAs (IsClosedImmersion (g ≫ embed B))
  obtain ⟨m,hm⟩ := Ordered.meets_minor B reg g mark
  exact propagates B g e Ordered.initial m hm

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
