import RationalCurves.JetAlgebra.GeneratedPowers
import RationalCurves.JetAlgebra.CoherentFiltration

/-! Actual descending maps between the recursively generated product-power
pieces. The map is obtained by dropping the last generator, using the
universal property of the image. Thus its cokernels are actual coherent
quotients, and the weight cutoff gives a finite rank/degree filtration.
No ideal-power dictionary or generator bound is assumed here. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι : Type} [Fintype ι]
  (F : HomogeneousFamily S ι)

def powerStepData (F : HomogeneousFamily S ι) : ∀ p m : ℕ,
    {φ : (F.power (p+1) m).1 ⟶ (F.power p m).1 //
      φ ≫ (F.power p m).2 = (F.power (p+1) m).2}
  | 0, m => ⟨(F.power 1 m).2, by simp only [power, Category.comp_id]⟩
  | p+1, m => by
    let a : biproduct (fun i : F.active m =>
        F.source i.1 ⊗ (F.power (p+1) (m-F.weight i.1)).1) ⟶ (F.power (p+1) m).1 :=
      biproduct.desc fun i =>
        (𝟙 (F.source i.1) ⊗ₘ (powerStepData F p (m-F.weight i.1)).1) ≫
          biproduct.ι (fun j : F.active m =>
            F.source j.1 ⊗ (F.power p (m-F.weight j.1)).1) i ≫
          factorThruImage (F.powerGen p m)
    have ha : a ≫ (F.power (p+1) m).2 = F.powerGen (p+1) m := by
      apply biproduct.hom_ext'
      intro i
      dsimp only [a]
      simp only [biproduct.ι_desc_assoc]
      change (𝟙 (F.source i.1) ⊗ₘ (powerStepData F p (m-F.weight i.1)).1) ≫
        biproduct.ι (fun j : F.active m => F.source j.1 ⊗ (F.power p (m-F.weight j.1)).1) i ≫
          factorThruImage (F.powerGen p m) ≫ image.ι (F.powerGen p m) = _
      rw [image.fac, show biproduct.ι (fun j : F.active m =>
          F.source j.1 ⊗ (F.power p (m-F.weight j.1)).1) i ≫ F.powerGen p m =
        (F.arrow i.1 ⊗ₘ (F.power p (m-F.weight i.1)).2) ≫
          S.mul (F.weight i.1) (m-F.weight i.1) ≫
          eqToHom (congrArg S.part (by have := i.2; omega)) from biproduct.ι_desc _ _]
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp,
        (powerStepData F p (m-F.weight i.1)).2]
      symm
      exact biproduct.ι_desc _ _
    let fact : MonoFactorisation (F.powerGen (p+1) m) :=
      { I := (F.power (p+1) m).1
        m := (F.power (p+1) m).2
        m_mono := F.power_mono (p+1) m
        e := a
        fac := ha }
    exact ⟨image.lift fact, image.lift_fac fact⟩

def powerStep (p m : ℕ) : (F.power (p+1) m).1 ⟶ (F.power p m).1 :=
  (F.powerStepData p m).1

@[reassoc (attr := simp)]
theorem powerStep_comp (p m : ℕ) :
    F.powerStep p m ≫ (F.power p m).2 = (F.power (p+1) m).2 :=
  (F.powerStepData p m).2

instance powerStep_mono (p m : ℕ) : Mono (F.powerStep p m) := by
  have := F.power_mono (p+1) m
  have : Mono (F.powerStep p m ≫ (F.power p m).2) := by
    rw [F.powerStep_comp]
    infer_instance
  exact mono_of_mono (F.powerStep p m) (F.power p m).2

def powerFactor (p m : ℕ) : Y.Modules := cokernel (F.powerStep p m)

theorem powerFactor_coherent [IsLocallyNoetherian Y]
    (hF : ∀ i, (F.source i).IsQuasicoherent) (p m : ℕ) [(S.part m).IsCoherent] :
    (F.powerFactor p m).IsCoherent := by
  have := F.power_coherent hF p m
  have := F.power_coherent hF (p+1) m
  exact coherent_cokernel (F.powerStep p m)

instance powerFactor_coherent_instance [IsLocallyNoetherian Y]
    [∀ i, (F.source i).IsQuasicoherent] (p m : ℕ) [(S.part m).IsCoherent] :
    (F.powerFactor p m).IsCoherent :=
  F.powerFactor_coherent (fun i => inferInstance) p m

end HomogeneousFamily

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)
  {S : C.toScheme.GradedQCAlgebra} {ι : Type} [Fintype ι]
  (F : HomogeneousFamily S ι)

theorem generated_power_degree_sum [∀ i, (F.source i).IsQuasicoherent]
    (d : ℕ) (hd : ∀ i, d ≤ F.weight i) (N m : ℕ) (hN : m < N*d)
    [(S.part m).IsCoherent] :
    coherentDegree C (S.part m) =
      ∑ p ∈ Finset.range N, coherentDegree C (F.powerFactor p m) := by
  have : ∀ p, (F.power p m).1.IsCoherent := fun p => F.power_coherent (fun i => inferInstance) p m
  exact coherent_filtration_degree C (fun p => (F.power p m).1)
    (fun p => F.powerStep p m) (fun p => F.powerStep_mono p m) N
    (F.power_isZero_of_weight d hd N m hN)

theorem generated_power_rank_sum [∀ i, (F.source i).IsQuasicoherent]
    (d : ℕ) (hd : ∀ i, d ≤ F.weight i) (N m : ℕ) (hN : m < N*d)
    [(S.part m).IsCoherent] :
    coherentRank (S.part m) =
      ∑ p ∈ Finset.range N, coherentRank (F.powerFactor p m) := by
  have : ∀ p, (F.power p m).1.IsCoherent := fun p => F.power_coherent (fun i => inferInstance) p m
  exact coherent_filtration_rank C (fun p => (F.power p m).1)
    (fun p => F.powerStep p m) (fun p => F.powerStep_mono p m) N
    (F.power_isZero_of_weight d hd N m hN)

end
end RationalCurves.JetAlgebra
