import FanoThreefolds.NativeDeformationCurveCharts
import FanoThreefolds.NativeDeformationCurveFromExtensions
import FanoThreefolds.NativeDeformationFanoExtensionContract
import FanoThreefolds.ClaudeDeformationInvariantsUnit03

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

private abbrev FibreInequality (X Z : SchemeOverField k) : Prop :=
  (Module.rank ℤ X.obj.picardGroup).toENat ≤ (Module.rank ℤ Z.obj.picardGroup).toENat ∧
  ∀ n : ℤ, AnticanonicalDivisible X n → AnticanonicalDivisible Z n

private theorem rank_of_fibre_iso {X Z : SchemeOverField k} (e : OverIso X Z) :
    (Module.rank ℤ Z.obj.picardGroup).toENat = (Module.rank ℤ X.obj.picardGroup).toENat := by
  obtain ⟨i, _⟩ := e
  exact congrArg Cardinal.toENat (Stacks.SheafOfModules.picardGroupAddEquivOfIso i).toIntLinearEquiv.rank_eq.symm

private theorem compare_in_affine_chart (extend : FanoAffineExtensions k) {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    [LocallyOfFiniteType b] (D : FanoFamily B b) (C : TopologicalSpace.IrreducibleCloseds B)
    (dim : topologicalKrullDim (C : Set B) = 1) (U : B.Opens) (hU : IsAffineOpen U)
    (x y : Spec (.of k) ⟶ B) (hx : x ≫ b = 𝟙 _) (hy : y ≫ b = 𝟙 _)
    (hxC : x (IsLocalRing.closedPoint k) ∈ (C : Set B))
    (hyC : y (IsLocalRing.closedPoint k) ∈ (C : Set B))
    (hxU : x (IsLocalRing.closedPoint k) ∈ U) (hyU : y (IsLocalRing.closedPoint k) ∈ U) :
    FibreInequality (fiberObject D.f y) (fiberObject D.f x) := by
  let j := hU.fromSpec
  letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra b U
  letI := Stacks.Algebraization.CurveThroughPoints.finiteType_sections b hU
  have in_range (z : Spec (.of k) ⟶ B) (hz : z (IsLocalRing.closedPoint k) ∈ U) :
      Set.range z ⊆ Set.range j := by
    rw [show Set.range j = ↑U from hU.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    change z t ∈ U
    have ht : t = (IsLocalRing.closedPoint k : Spec (.of k)) := Subsingleton.elim _ _
    exact ht.symm ▸ hz
  let x' := IsOpenImmersion.lift j x (in_range x hxU)
  let y' := IsOpenImmersion.lift j y (in_range y hyU)
  have hxj : x' ≫ j = x := IsOpenImmersion.lift_fac _ _ _
  have hyj : y' ≫ j = y := IsOpenImmersion.lift_fac _ _ _
  have hx' : x' ≫ j ≫ b = 𝟙 _ := by rw [← Category.assoc, hxj, hx]
  have hy' : y' ≫ j ≫ b = 𝟙 _ := by rw [← Category.assoc, hyj, hy]
  obtain ⟨η, hη⟩ := QuasiSober.sober C.isIrreducible' C.isClosed'
  have hηU := (hη.specializes hxC).mem_open U.isOpen hxU
  let p := hU.primeIdealOf ⟨η, hηU⟩
  have hp : j p = η := hU.fromSpec_primeIdealOf _
  have generic : IsGenericPoint (j p) (C : Set B) := by rwa [hp]
  have prime_le {z : Spec (.of k) ⟶ Spec Γ(B, U)}
      (h : j (z (IsLocalRing.closedPoint k)) ∈ (C : Set B)) :
      p.asIdeal ≤ (z (IsLocalRing.closedPoint k)).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).2
      (j.isOpenEmbedding.isInducing.specializes_iff.1 (generic.specializes h))
  have hpx : p.asIdeal ≤ (x' (IsLocalRing.closedPoint k)).asIdeal := prime_le
    (by
      change (x' ≫ j) (IsLocalRing.closedPoint k) ∈ (C : Set B)
      rw [hxj]
      exact hxC)
  have hpy : p.asIdeal ≤ RingHom.ker (Spec.preimage y').hom := by
    rw [← affine_point_asIdeal]
    apply prime_le
    change (y' ≫ j) (IsLocalRing.closedPoint k) ∈ (C : Set B)
    rw [hyj]
    exact hyC
  have hdim := (dimension_of_chart_prime j p (C : Set B) generic).trans dim.le
  let F := baseFamily₄₆ D j
  have ey : Spec.map (CommRingCat.ofHom (Spec.preimage y').hom) = y' := Spec.map_preimage y'
  let _ : IsNoetherianRing Γ(B, U) := Algebra.FiniteType.isNoetherianRing k _
  have hsur := affine_point_surjective (j ≫ b) y' hy'
  have htri : Spec.map (CommRingCat.ofHom (Spec.preimage y').hom) ≫ j ≫ b = 𝟙 _ := by rwa [ey]
  have cmp := compare_affine_curve_fibres_of_extensions F x' hx' (Spec.preimage y').hom
    hsur htri p.asIdeal hdim hpx hpy (extend F _ hsur htri)
  rw [ey] at cmp
  have equiv_at (z : Spec (.of k) ⟶ Spec Γ(B, U)) (hz : z ≫ j ≫ b = 𝟙 _) :
      OverIso (fiberObject F.f z) (fiberObject D.f (z ≫ j)) :=
    ((deformation_base_change B b D _ (j ≫ b) j rfl).2.2 z hz).1
  have ex := equiv_at x' hx'
  have ey' := equiv_at y' hy'
  rw [hxj] at ex
  rw [hyj] at ey'
  constructor
  · rw [rank_of_fibre_iso ey', rank_of_fibre_iso ex]
    exact cmp.1
  · intro n hn
    exact (anticanonicalDivisible_iff_of_overIso ex n).1
      (cmp.2 n ((anticanonicalDivisible_iff_of_overIso ey' n).2 hn))

theorem curveComparison_of_affine_extensions (extend : FanoAffineExtensions k) :
  ∀ (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) (D : FanoFamily B b),
    LocallyOfFiniteType b → QuasiCompact b →
    ∀ C : TopologicalSpace.IrreducibleCloseds B, topologicalKrullDim (C : Set B) = 1 →
    ∀ x y : Spec (.of k) ⟶ B, x ≫ b = 𝟙 _ → y ≫ b = 𝟙 _ →
      x (IsLocalRing.closedPoint k) ∈ (C : Set B) →
      y (IsLocalRing.closedPoint k) ∈ (C : Set B) →
      (Module.rank ℤ (fiberObject D.f y).obj.picardGroup).toENat ≤
          (Module.rank ℤ (fiberObject D.f x).obj.picardGroup).toENat ∧
        ∀ n : ℤ, AnticanonicalDivisible (fiberObject D.f y) n →
          AnticanonicalDivisible (fiberObject D.f x) n := by
  intro B b D hft hqc C dim x y hx hy hxC hyC
  letI := hft
  let R (a b : Spec (.of k) ⟶ B) : Prop := FibreInequality (k := k) (fiberObject D.f b) (fiberObject D.f a)
  exact compare_through_curve_charts b C R
    (fun _ _ _ h₁ h₂ => ⟨h₂.1.trans h₁.1, fun n h => h₁.2 n (h₂.2 n h)⟩)
    (compare_in_affine_chart extend D C dim) x y hx hy hxC hyC

end FanoThreefolds.PanelF.Claude20261208
