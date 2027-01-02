import RationalCurves.JetAlgebra.DoubleFactorIdealKernel
import RationalCurves.JetAlgebra.MixedWordMaps

/-! Actual multiplication by graded scalars preserves every coherent
mixed power. The proof adapts the checked pure-power multiplication
calculation to the second image recursion. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι κ : Type}
  [Fintype ι] [Fintype κ] (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)

theorem mixedLandsIn_self (p i m : ℕ) :
    F.MixedLandsIn G (F.mixedPower G p i m).2 p i := cokernel.condition _

theorem mixedLandsIn_of_epi {A B : Y.Modules} {m p i : ℕ} (a : A ⟶ B) [Epi a]
    {f : B ⟶ S.part m} (hf : F.MixedLandsIn G (a ≫ f) p i) : F.MixedLandsIn G f p i := by
  dsimp only [MixedLandsIn] at *
  exact (cancel_epi a).1 (by rw [← Category.assoc,hf,comp_zero])

theorem mixedLandsIn_of_whiskerLeft_biproduct {τ : Type} [Fintype τ]
    (A : Y.Modules) (B : τ → Y.Modules) {m p i : ℕ} (f : A ⊗ biproduct B ⟶ S.part m)
    (h : ∀ j, F.MixedLandsIn G ((A ◁ biproduct.ι B j) ≫ f) p i) : F.MixedLandsIn G f p i := by
  dsimp only [MixedLandsIn] at *
  apply biproduct_whiskerLeft_hom_ext A B _ 0
  intro j
  rw [comp_zero,← Category.assoc,h j]

theorem ι_mixedGen (p i m : ℕ) (j : G.active m) :
    biproduct.ι (C := Y.Modules)
      (fun j : G.active m => G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1) j ≫
        F.mixedGen G p i m =
      (G.arrow j.1 ⊗ₘ (F.mixedPower G p i (m-G.weight j.1)).2) ≫
        S.mul (G.weight j.1) (m-G.weight j.1) ≫
        eqToHom (congrArg S.part (by have := j.2; omega)) := biproduct.ι_desc _ _

theorem mixedLandsIn_whiskerLeft_mul (p : ℕ) :
    ∀ i : ℕ, ∀ {A : Y.Modules} {m : ℕ} {f : A ⟶ S.part m}, F.MixedLandsIn G f p i →
      ∀ d : ℕ, F.MixedLandsIn G ((S.part d ◁ f) ≫ S.mul d m) p i := by
  intro i
  induction i with
  | zero =>
    intro A m f hf d
    exact F.landsIn_whiskerLeft_mul p hf d
  | succ i ih =>
    intro A m f hf d
    obtain ⟨g,rfl⟩ := (F.mixedLandsIn_iff_exists G f p (i+1)).mp hf
    rw [whiskerLeft_comp,Category.assoc]
    apply F.mixedLandsIn_comp G
    change F.MixedLandsIn G ((S.part d ◁ image.ι (F.mixedGen G p i m)) ≫ S.mul d m) p (i+1)
    letI : Epi (S.part d ◁ factorThruImage (F.mixedGen G p i m)) := epi_whiskerLeft _
    apply F.mixedLandsIn_of_epi G (S.part d ◁ factorThruImage (F.mixedGen G p i m))
    rw [← Category.assoc,← whiskerLeft_comp,image.fac]
    apply F.mixedLandsIn_of_whiskerLeft_biproduct G
    intro j
    rw [← Category.assoc,← whiskerLeft_comp,F.ι_mixedGen G p i m j,
      scalar_generator_swap d (G.weight j.1) (m-G.weight j.1) m (G.arrow j.1)
        (F.mixedPower G p i (m-G.weight j.1)).2 (by have := j.2; omega)]
    apply F.mixedLandsIn_comp
    apply F.mixedLandsIn_comp
    apply F.mixedLandsIn_comp
    exact F.mixedLandsIn_eqToHom G (by have := j.2; omega)
      (F.mixedLandsIn_generator_mul_transport G (ih (F.mixedLandsIn_self G p i _) d) j.1 rfl)

def mixedScalarAction (p i d m : ℕ) :
    S.part d ⊗ (F.mixedPower G p i m).1 ⟶ (F.mixedPower G p i (d+m)).1 := by
  letI := F.mixedPower_mono G p i (d+m)
  exact Abelian.monoLift _ ((S.part d ◁ (F.mixedPower G p i m).2) ≫ S.mul d m)
    (F.mixedLandsIn_whiskerLeft_mul G p i (F.mixedLandsIn_self G p i m) d)

@[reassoc (attr := simp)]
theorem mixedScalarAction_comp (p i d m : ℕ) :
    F.mixedScalarAction G p i d m ≫ (F.mixedPower G p i (d+m)).2 =
      (S.part d ◁ (F.mixedPower G p i m).2) ≫ S.mul d m := by
  letI := F.mixedPower_mono G p i (d+m)
  exact Abelian.monoLift_comp _ _ _

end HomogeneousFamily
end
end RationalCurves.JetAlgebra
