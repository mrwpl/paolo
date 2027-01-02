import RationalCurves.HomogeneousFraction

/-! The overlap of two coordinate opens detects denominators.
The cancellation here only requires a domain. -/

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

def originPrime (hm : 0 < m) (hf : f ∈ 𝒜 m) (h : f ≠ 0) : Proj 𝒜 :=
  show ProjectiveSpectrum 𝒜 from
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := fun e => h (show f ∈ (⊥ : HomogeneousIdeal 𝒜) from
          e (HomogeneousIdeal.mem_irrelevant_of_mem _ hm hf)) }

theorem clear_denominators (x : Proj 𝒜)
    {b d : x.asHomogeneousIdeal.toIdeal.primeCompl} {a c : A}
    (he : Localization.mk a b = Localization.mk c d) : d.val * a = b.val * c := by
  obtain ⟨t,ht⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp he)
  have ht' : t.val ≠ 0 := fun h => t.property (by rw [h]; exact x.asHomogeneousIdeal.toIdeal.zero_mem)
  exact mul_left_cancel₀ ht' ht

theorem unique (hm : 0 < m) (hf : f ∈ 𝒜 m) (h : f ≠ 0) :
    Function.Injective (fun a : 𝒜 m => Proj.twistSection 𝒜 a.1 a.2) := by
  intro a b he
  let x := originPrime 𝒜 hm hf h
  have hc := congrArg (fun s => values 𝒜 (m := m) s x) he
  change values 𝒜 (m := m) (Proj.twistSection 𝒜 a.1 a.2) x =
    values 𝒜 (m := m) (Proj.twistSection 𝒜 b.1 b.2) x at hc
  rw [values_of,values_of] at hc
  apply Subtype.ext
  simpa using clear_denominators 𝒜 x hc

def Separates (f g : A) : Prop :=
  ∀ (n l : ℕ) (a : A), f ^ n ∣ g ^ l * a → f ^ n ∣ a

theorem no_pole (hm : 0 < m) (hf : f ∈ 𝒜 m) (hg : g ∈ 𝒜 m) (hn : f ≠ 0)
    (hn' : g ≠ 0) (hd : Separates f g) (s : Γ(Proj.twist 𝒜 (m : ℤ),⊤)) :
    ∃ q : 𝒜 m, ∀ z : Proj.basicOpen 𝒜 f,
        values 𝒜 (m := m) s z.1 = Localization.mk q.1 1 := by
  let x := originPrime 𝒜 hm hf hn
  obtain ⟨n,a,ha,h⟩ := fraction 𝒜 hm hf s
  obtain ⟨l,b,_,h'⟩ := fraction 𝒜 hm hg s
  have he : g ^ l * a = f ^ n * b :=
    clear_denominators 𝒜 x ((h ⟨x,hn⟩).symm.trans (h' ⟨x,hn'⟩))
  obtain ⟨q,hq⟩ := hd n l a ⟨b,he⟩
  refine ⟨DirectSum.decompose 𝒜 q m,fun z => ?_⟩
  rw [h,Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  change 1 * a = f ^ n * (DirectSum.decompose 𝒜 q m : A)
  rw [one_mul,← DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 (SetLike.pow_mem_graded n hf),
    ← hq,DirectSum.decompose_of_mem_same 𝒜 ha]

end
end RationalCurves.ProjectiveSections
