import FanoThreefolds.ClaudeGenusEightExistenceUnit10

/-! Every point of the universal family over a Jacobian-regular rational point lies in the
basic open of some Jacobian minor, hence in an open on which the family is smooth of relative
dimension three. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (Vars)
universe u
namespace FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem specialize_surjective (k : Type u) [Field k] (L₀ : Fin 5 → Lin k) :
    Function.Surjective (specialize k L₀) := fun a =>
  ⟨MvPolynomial.C a, by simp [specialize]⟩

theorem local_smooth_of_full (k : Type u) [Field k] [IsAlgClosed k] (L₀ : Fin 5 → Lin k)
    (full : ∀ t, API20261208.GenusEight.Jets.Full (API20261208.GenusEight.Frame.equation t ∘ L₀))
    (x : (Ring.univ k).subscheme)
    (hx0 : Ring.project k x = point k L₀ (IsLocalRing.closedPoint k)) :
    ∃ V : (Ring.univ k).subscheme.Opens, x ∈ V ∧
      SmoothOfRelativeDimension 3 (V.ι ≫ Ring.project k) := by
  let X := (Ring.univ k).subscheme
  have hcov : x ∈ ⨆ t, subschemeChart (univι k) t := by
    rw [iSup_subschemeChart_eq_top (univι k)]; trivial
  obtain ⟨t, hx⟩ := Opens.mem_iSup.mp hcov
  let V := subschemeChart (univι k) t
  have hV : IsAffineOpen V := isAffineOpen_subschemeChart (univι k) t
  let P := hV.primeIdealOf ⟨x, hx⟩
  have memb (s : Γ(X, V)) : x ∈ X.basicOpen s ↔ s ∉ P.asIdeal := by
    have h1 : hV.fromSpec P = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
    have h2 : P ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen s ↔ s ∉ P.asIdeal := by
      rw [hV.fromSpec_preimage_basicOpen]; exact PrimeSpectrum.mem_basicOpen _ _
    have h3 : hV.fromSpec P ∈ X.basicOpen s ↔ s ∉ P.asIdeal := h2
    rw [h1] at h3
    exact h3
  let q : Ideal (QRing (eqs k t)) := P.asIdeal.comap (chartEquiv k t).toRingHom
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : ∀ a ∈ RingHom.ker (specialize k L₀),
      algebraMap (Coeff k) (QRing (eqs k t)) a ∈ q := by
    intro a ha
    change chartEquiv k t (algebraMap (Coeff k) (ChartRing k t) a) ∈ P.asIdeal
    have hc := RingHom.congr_fun (chart_structure_map k t) a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hc
    rw [← hc]
    by_contra hn
    have hxb := (memb _).mpr hn
    have key := Scheme.basicOpen_appLE (Ring.project k) (subschemeChart (univι k) t) ⊤ le_top
      ((Scheme.ΓSpecIso (.of (Coeff k))).inv a)
    have hxb' : x ∈ subschemeChart (univι k) t ⊓
        Ring.project k ⁻¹ᵁ (Space k).basicOpen ((Scheme.ΓSpecIso (.of (Coeff k))).inv a) := by
      rw [← key]; exact hxb
    have hfx : Ring.project k x ∈ (Space k).basicOpen
        ((Scheme.ΓSpecIso (.of (Coeff k))).inv a) := hxb'.2
    rw [hx0] at hfx
    have hb := basicOpen_eq_of_affine (R := CommRingCat.of (Coeff k)) a
    rw [hb] at hfx
    exact ((mem_basicOpen_point k L₀ a).mp hfx) (RingHom.mem_ker.mp ha)
  have hspan : Ideal.span (Set.range (jacobian
      (fun i => MvPolynomial.map (specialize k L₀) (eqs k t i)))) = ⊤ := by
    have h : (fun i => MvPolynomial.map (specialize k L₀) (eqs k t i)) =
        API20261208.GenusEight.Frame.equation t ∘ L₀ := funext (map_eqs k L₀ t)
    rw [h]
    exact span_jacobian_eq_top _ (full t)
  obtain ⟨e, he⟩ := exists_jacobian_notMem (specialize k L₀) (specialize_surjective k L₀)
    (eqs k t) q hq hspan
  exact ⟨jacOpen k t e, (memb _).mpr he, smooth_jacOpen k t e⟩

end
end FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart
