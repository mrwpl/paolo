import RationalCurves.JetAlgebra.MixedPowers

/-! Descending maps for the actual mixed products. The first map uses the
proved multiplication stability of the high power. Subsequent maps use
the universal property of images, dropping the last radial generator. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι κ : Type}
  [Fintype ι] [Fintype κ] (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)

theorem mixedToPower_zero (p m : ℕ) : F.mixedToPower G p 0 m = 𝟙 (F.power p m).1 := by
  have := F.power_mono p m
  apply (cancel_mono (F.power p m).2).1
  rw [F.mixedToPower_comp]
  change (F.power p m).2 = 𝟙 _ ≫ (F.power p m).2
  rw [Category.id_comp]

def mixedStepData (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ) (p : ℕ) :
    ∀ i m : ℕ, {φ : (F.mixedPower G p (i+1) m).1 ⟶ (F.mixedPower G p i m).1 //
      φ ≫ (F.mixedPower G p i m).2 = (F.mixedPower G p (i+1) m).2}
  | 0, m => ⟨F.mixedToPower G p 1 m, F.mixedToPower_comp G p 1 m⟩
  | i+1, m => by
    let a : biproduct (fun j : G.active m =>
        G.source j.1 ⊗ (F.mixedPower G p (i+1) (m-G.weight j.1)).1) ⟶
        (F.mixedPower G p (i+1) m).1 :=
      biproduct.desc fun j =>
        (𝟙 (G.source j.1) ⊗ₘ (mixedStepData F G p i (m-G.weight j.1)).1) ≫
          biproduct.ι (fun l : G.active m =>
            G.source l.1 ⊗ (F.mixedPower G p i (m-G.weight l.1)).1) j ≫
          factorThruImage (F.mixedGen G p i m)
    have ha : a ≫ (F.mixedPower G p (i+1) m).2 = F.mixedGen G p (i+1) m := by
      apply biproduct.hom_ext'
      intro j
      dsimp only [a]
      simp only [biproduct.ι_desc_assoc]
      change (𝟙 (G.source j.1) ⊗ₘ (mixedStepData F G p i (m-G.weight j.1)).1) ≫
        biproduct.ι (fun l : G.active m => G.source l.1 ⊗ (F.mixedPower G p i (m-G.weight l.1)).1) j ≫
          factorThruImage (F.mixedGen G p i m) ≫ image.ι (F.mixedGen G p i m) = _
      rw [image.fac, show biproduct.ι (fun l : G.active m =>
          G.source l.1 ⊗ (F.mixedPower G p i (m-G.weight l.1)).1) j ≫ F.mixedGen G p i m =
        (G.arrow j.1 ⊗ₘ (F.mixedPower G p i (m-G.weight j.1)).2) ≫
          S.mul (G.weight j.1) (m-G.weight j.1) ≫
          eqToHom (congrArg S.part (by have := j.2; omega)) from biproduct.ι_desc _ _]
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp,
        (mixedStepData F G p i (m-G.weight j.1)).2]
      symm
      exact biproduct.ι_desc _ _
    let fact : MonoFactorisation (F.mixedGen G p (i+1) m) :=
      { I := (F.mixedPower G p (i+1) m).1
        m := (F.mixedPower G p (i+1) m).2
        m_mono := F.mixedPower_mono G p (i+1) m
        e := a
        fac := ha }
    exact ⟨image.lift fact, image.lift_fac fact⟩

def mixedStep (p i m : ℕ) : (F.mixedPower G p (i+1) m).1 ⟶ (F.mixedPower G p i m).1 :=
  (F.mixedStepData G p i m).1

@[reassoc (attr := simp)]
theorem mixedStep_comp (p i m : ℕ) :
    F.mixedStep G p i m ≫ (F.mixedPower G p i m).2 = (F.mixedPower G p (i+1) m).2 :=
  (F.mixedStepData G p i m).2

instance mixedStep_mono (p i m : ℕ) : Mono (F.mixedStep G p i m) := by
  have := F.mixedPower_mono G p (i+1) m
  have : Mono (F.mixedStep G p i m ≫ (F.mixedPower G p i m).2) := by
    rw [F.mixedStep_comp]
    infer_instance
  exact mono_of_mono (F.mixedStep G p i m) (F.mixedPower G p i m).2

@[reassoc (attr := simp)]
theorem mixedStep_toPower (p i m : ℕ) :
    F.mixedStep G p i m ≫ F.mixedToPower G p i m = F.mixedToPower G p (i+1) m := by
  have := F.power_mono p m
  apply (cancel_mono (F.power p m).2).1
  simp only [Category.assoc, F.mixedToPower_comp, F.mixedStep_comp]

end HomogeneousFamily
end
end RationalCurves.JetAlgebra
