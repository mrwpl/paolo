import RationalCurves.VariablePowers

/-! Global sections on absolute weighted Proj. We use the generic
point of a graded domain to test equality in the twisting sheaf.
No generation in degree one or factoriality of the base is used. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MiyaokaMori.WeightedJets.ProjTwisting Opposite HomogeneousLocalization
universe u
namespace RationalCurves.ProjectiveSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3100

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {m : ℕ} {f g : A}

variable [IsDomain A]

theorem detect (hm : 0 < m) (hf : f ∈ 𝒜 m) (h : f ≠ 0)
    (s : Γ(Proj.twist 𝒜 (m : ℤ),⊤)) (hz : values 𝒜 (m := m) s (originPrime 𝒜 hm hf h) = 0) :
    s = 0 := by
  let x := originPrime 𝒜 hm hf h
  apply Subtype.ext
  funext z
  obtain ⟨U,hu,t,ht⟩ := (show sectionsSubmodule 𝒜 (m : ℤ) ⊤ from s).2 z
  have hspec : x ⤳ (z.1 : Proj 𝒜) :=
    specializes_iff_mem_closure.mpr ((ProjectiveSpectrum.le_iff_mem_closure (𝒜 := 𝒜) x z.1).mp
      (bot_le : (⊥ : HomogeneousIdeal 𝒜) ≤ z.1.asHomogeneousIdeal))
  have hx : x ∈ U := hspec.mem_open U.2 hu
  rcases ht with ht | ⟨i,j,a,b,_,hb,he⟩
  · exact congrFun ht ⟨z.1,hu⟩
  · have ha := clear_denominators 𝒜 x
      ((he ⟨x,hx⟩).symm.trans (hz.trans (Localization.mk_zero 1).symm))
    have ha' : a.1 = 0 := by simpa using ha
    exact (he ⟨z.1,hu⟩).trans (by rw [ha']; exact Localization.mk_zero _)

theorem bijective_of_pair (hm : 0 < m) (hf : f ∈ 𝒜 m) (hg : g ∈ 𝒜 m)
    (hn : f ≠ 0) (hn' : g ≠ 0) (hd : Separates f g) :
    Function.Bijective (fun a : 𝒜 m => Proj.twistSection 𝒜 a.1 a.2) := by
  refine ⟨unique 𝒜 hm hf hn,fun s => ?_⟩
  obtain ⟨q,hq⟩ := no_pole 𝒜 hm hf hg hn hn' hd s
  refine ⟨q,sub_eq_zero.mp (detect 𝒜 hm hf hn _ ?_)⟩
  exact sub_eq_zero.mpr (hq ⟨originPrime 𝒜 hm hf hn,hn⟩).symm

universe v
variable {R : Type u} [CommRing R] [IsDomain R] {I : Type v}

omit [IsDomain A] in
theorem bijective (w : I → ℕ) (e : A ≃+* MvPolynomial I R)
    (he : ∀ d a, a ∈ 𝒜 d ↔ (e a).IsWeightedHomogeneous w d)
    (i j : I) (hne : i ≠ j) (h : ∀ j, w j ∣ m) (hm : 0 < m) :
    Function.Bijective (fun a : 𝒜 m => Proj.twistSection 𝒜 a.1 a.2) := by
  letI : IsDomain A := e.injective.isDomain e
  obtain ⟨f,g,hf,hg,hn,hn',hd⟩ := has_pair 𝒜 w e he i j hne h
  exact bijective_of_pair 𝒜 hm hf hg hn hn' hd

end
end RationalCurves.ProjectiveSections
