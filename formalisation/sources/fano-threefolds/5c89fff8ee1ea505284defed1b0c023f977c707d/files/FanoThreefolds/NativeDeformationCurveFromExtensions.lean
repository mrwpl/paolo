import FanoThreefolds.NativeDeformationExtensionData
import FanoThreefolds.ClaudeDeformationInvariantsUnit47
import FanoThreefolds.ClaudeDeformationInvariantsUnit46

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules (pullbackPicardHom)
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

/-- Compare the two actual rational fibres in an affine chart of a curve.
The prime specifies the common generic point; the rank inequality is oriented
from the fibre whose finite set of classes is extended. -/
theorem compare_affine_curve_fibres_of_extensions {k A : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {b : Spec (.of A) ⟶ Spec (.of k)} [LocallyOfFiniteType b] (D : FanoFamily _ b)
    (x : Spec (.of k) ⟶ Spec (.of A)) (hx : x ≫ b = 𝟙 _)
    (φ : A →+* k) (hφ : Function.Surjective φ)
    (hy : Spec.map (CommRingCat.ofHom φ) ≫ b = 𝟙 _)
    (p : Ideal A) [p.IsPrime] (hdim : ringKrullDim (A ⧸ p) ≤ 1)
    (hpx : p ≤ (x (IsLocalRing.closedPoint k)).asIdeal) (hpy : p ≤ RingHom.ker φ)
    (extend : FinitePicardExtensionsAt D.f φ) :
    (Module.rank ℤ (fiberObject D.f (Spec.map (CommRingCat.ofHom φ))).obj.picardGroup).toENat ≤
       (Module.rank ℤ (fiberObject D.f x).obj.picardGroup).toENat ∧
    ∀ n : ℤ, AnticanonicalDivisible (fiberObject D.f (Spec.map (CommRingCat.ofHom φ))) n →
      AnticanonicalDivisible (fiberObject D.f x) n := by
  classical
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ
  letI : IsLocalRing (AdicCompletion (RingHom.ker φ) A) := completion_isLocalRing₄₇ _
  let mx := (x (IsLocalRing.closedPoint k)).asIdeal
  letI : mx.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1
    (pointEquivClosedPoint b ⟨x, hx⟩).2
  apply compare_of_core₄₅ (D.fano _ hy) (D.fano _ hx)
  intro s
  obtain ⟨S, hS, yS, hyS, jS, h₁, h₂, hc⟩ :=
    extend s
  let t := Spec.map (CommRingCat.ofHom (algebraMap A S))
  letI : Algebra.FiniteType A S := S.fg_iff_finiteType.mp hS
  letI : LocallyOfFiniteType t := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType A S))
  letI : ConnectedSpace (Spec (.of S)) := connectedSpace_subalgebra₄₇ S
  obtain ⟨Q, hQ, hQp⟩ := completion_exists_prime₄₇ (RingHom.ker φ) p hpy
  letI := hQ
  let q := Q.comap S.val.toRingHom
  letI : q.IsPrime := Ideal.comap_isPrime _ _
  have hqp : q.comap (algebraMap A S) = p := hQp
  obtain ⟨R, rRing, rDedekind, a, ha, ⟨M, hM, hMx⟩, d, hd, w, hw⟩ :=
    exists_curve_cover₄₇ k A p hdim S q hqp mx hpx
  letI := rRing
  letI := rDedekind
  letI := hM
  let e := Spec.map (CommRingCat.ofHom a)
  letI : LocallyOfFiniteType e := HasRingHomProperty.Spec_iff.mpr ha
  have point_eq : e (⟨M, inferInstance⟩ : PrimeSpectrum R) = x (IsLocalRing.closedPoint k) := by
    apply PrimeSpectrum.ext
    exact hMx
  obtain ⟨xR, hxR, _⟩ := exists_rational_lift₄₆ e Set.univ isOpen_univ x
    ⟨(⟨M, inferInstance⟩ : PrimeSpectrum R), Set.mem_univ _, point_eq⟩
  let V : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen d
  let u := (basicOpenIsoSpecAway (R := .of R) d).hom
  let h : V.toScheme ⟶ Spec (.of S) := u ≫ Spec.map (CommRingCat.ofHom w)
  have triangle : h ≫ t = V.ι ≫ e := by
    change (u ≫ Spec.map (CommRingCat.ofHom w)) ≫ Spec.map (CommRingCat.ofHom (algebraMap A S)) = _
    rw [Category.assoc, ← Spec.map_comp]
    change u ≫ Spec.map (CommRingCat.ofHom (w.comp (algebraMap A S))) = _
    rw [hw]
    change u ≫ Spec.map (CommRingCat.ofHom a ≫ CommRingCat.ofHom (algebraMap R (Localization.Away d))) = _
    rw [Spec.map_comp, ← Category.assoc, basicOpenIsoSpecAway_hom_SpecMap]
  let gen : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  have hgen : gen ∈ V := hd
  let v₀ : V.toScheme := ⟨gen, hgen⟩
  obtain ⟨v, hv, _⟩ := exists_rational_lift₄₆ (V.ι ≫ e ≫ b) Set.univ isOpen_univ (𝟙 _)
    ⟨v₀, Set.mem_univ _, Subsingleton.elim _ _⟩
  exact core_of_data₄₆ D hx hy t yS hyS jS h₁ h₂ e xR hxR V h triangle v hv s hc

end FanoThreefolds.PanelF.Claude20261208
