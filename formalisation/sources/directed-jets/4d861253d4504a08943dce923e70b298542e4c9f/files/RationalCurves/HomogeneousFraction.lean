import RationalCurves.DensityOfSections
import MiyaokaMori.AlgebraicGeometry.Proj.Twist.Stacks01mw

/-! On a degree-m coordinate open, express a section of O(m)
as a single homogeneous fraction. Work directly with the
localization values of the actual sheaf on Proj. -/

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

abbrev values (s : Γ(Proj.twist 𝒜 (m : ℤ),⊤)) (x : Proj 𝒜) : Fiber 𝒜 x :=
  (show sectionsSubmodule 𝒜 (m : ℤ) ⊤ from s).1 ⟨x,trivial⟩

theorem values_of (a : A) (ha : a ∈ 𝒜 m) (x : Proj 𝒜) :
    values 𝒜 (m := m) (Proj.twistSection 𝒜 a ha) x = Localization.mk a 1 := rfl

def denom (z : Proj.basicOpen 𝒜 f) (n : ℕ) : z.1.asHomogeneousIdeal.toIdeal.primeCompl :=
  ⟨f ^ n,Submonoid.powers_le.mpr z.2 ⟨n,rfl⟩⟩

theorem away_value (hf : f ∈ 𝒜 m) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • m))
    (z : Proj.basicOpen 𝒜 f) :
    ((Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf n a ha) :
        (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj (op (Proj.basicOpen 𝒜 f))).1 z).val =
      Localization.mk a (denom 𝒜 z n) := by
  erw [ProjectiveSpectrum.Proj.awayToSection_apply]
  rw [Away.val_mk,Localization.mk_eq_mk',Localization.mk_eq_mk',IsLocalization.map_mk']
  rfl

theorem fraction (hm : 0 < m) (hf : f ∈ 𝒜 m) (s : Γ(Proj.twist 𝒜 (m : ℤ),⊤)) :
    ∃ (n : ℕ) (a : A), a ∈ 𝒜 (n • m + m) ∧
      ∀ z : Proj.basicOpen 𝒜 f, values 𝒜 (m := m) s z.1 = Localization.mk a (denom 𝒜 z n) := by
  have hn : ∀ z : Proj.basicOpen 𝒜 f, f ∉ z.1.asHomogeneousIdeal := fun z => z.2
  let E := homogeneousFrameSectionEquiv 𝒜 m f hf hn
  let t : sectionsSubmodule 𝒜 (m : ℤ) (Proj.basicOpen 𝒜 f) :=
    (Proj.twist 𝒜 (m : ℤ)).res le_top s
  have : IsIso (Proj.awayToSection 𝒜 f) := by
    rw [← Proj.basicOpenIsoAway_hom 𝒜 f hf hm]
    infer_instance
  obtain ⟨r,hr⟩ := (ConcreteCategory.bijective_of_isIso (Proj.awayToSection 𝒜 f)).2 (E.symm t)
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective 𝒜 hf r
  have eq : E (Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf n a ha)) = t := E.eq_symm_apply.mp hr
  refine ⟨n,a * f,SetLike.mul_mem_graded ha hf,fun z => ?_⟩
  change t.1 z = _
  rw [← eq]
  change (multiplySection 𝒜 m f hf _ (Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf n a ha))).1 z = _
  rw [multiplySection_val,away_value 𝒜 hf,Localization.mk_mul,mul_one]

end
end RationalCurves.ProjectiveSections
