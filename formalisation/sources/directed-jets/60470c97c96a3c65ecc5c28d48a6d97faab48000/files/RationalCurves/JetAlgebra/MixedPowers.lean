import RationalCurves.JetAlgebra.GeneratedPowerActions

/-! Coherent weight pieces of mixed high/radial products. Starting from an
actual high-power piece, the second recursion multiplies by the actual
radial generator maps. Multiplication stability constructs the inclusion
in the original high power. The affine ideal-power dictionary is separate. -/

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

def mixedPower (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ) (p : ℕ) :
    ℕ → ∀ m : ℕ, Σ M : Y.Modules, M ⟶ S.part m
  | 0, m => F.power p m
  | i+1, m =>
    let g : biproduct (fun j : G.active m =>
        G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1) ⟶ S.part m :=
      biproduct.desc fun j =>
        (G.arrow j.1 ⊗ₘ (F.mixedPower G p i (m-G.weight j.1)).2) ≫
          S.mul (G.weight j.1) (m-G.weight j.1) ≫
          eqToHom (congrArg S.part (by have := j.2; omega))
    ⟨image g, image.ι g⟩

def mixedGen (p i m : ℕ) : biproduct (fun j : G.active m =>
      G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1) ⟶ S.part m :=
  biproduct.desc fun j =>
    (G.arrow j.1 ⊗ₘ (F.mixedPower G p i (m-G.weight j.1)).2) ≫
      S.mul (G.weight j.1) (m-G.weight j.1) ≫
      eqToHom (congrArg S.part (by have := j.2; omega))

theorem mixedPower_zero (p m : ℕ) : F.mixedPower G p 0 m = F.power p m := rfl
theorem mixedPower_succ (p i m : ℕ) :
    F.mixedPower G p (i+1) m = ⟨image (F.mixedGen G p i m), image.ι _⟩ := rfl

theorem mixedPower_mono (p i m : ℕ) : Mono (F.mixedPower G p i m).2 := by
  cases i with
  | zero => exact F.power_mono p m
  | succ i => exact (inferInstance : Mono (image.ι (F.mixedGen G p i m)))

theorem mixedPower_quasicoherent (hF : ∀ j, (F.source j).IsQuasicoherent)
    (hG : ∀ j, (G.source j).IsQuasicoherent) (p i m : ℕ) :
    (F.mixedPower G p i m).1.IsQuasicoherent := by
  induction i generalizing m with
  | zero => exact F.power_quasicoherent hF p m
  | succ i ih =>
    have hsrc : ∀ j : G.active m,
        (G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1).IsQuasicoherent := by
      intro j
      have := hG j.1
      have := ih (m-G.weight j.1)
      exact isQuasicoherent_tensorObj _ _
    have := isQuasicoherent_biproduct _ hsrc
    have := S.quasicoherent m
    exact isQuasicoherent_image (F.mixedGen G p i m)

theorem mixedPower_coherent [IsLocallyNoetherian Y]
    (hF : ∀ j, (F.source j).IsQuasicoherent) (hG : ∀ j, (G.source j).IsQuasicoherent)
    (p i m : ℕ) [(S.part m).IsCoherent] : (F.mixedPower G p i m).1.IsCoherent := by
  have := F.mixedPower_quasicoherent G hF hG p i m
  have := F.mixedPower_mono G p i m
  exact isCoherent_of_mono (F.mixedPower G p i m).2

theorem mixedPower_cutoff (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)
    (d e : ℕ) (hF : ∀ j, d ≤ F.weight j) (hG : ∀ j, e ≤ G.weight j) (p : ℕ) :
    ∀ i m : ℕ, m < p*d+i*e → IsZero (F.mixedPower G p i m).1
  | 0, m, h => F.power_isZero_of_weight d hF p m (by simpa using h)
  | i+1, m, h => by
    have hsrc : IsZero (biproduct (fun j : G.active m =>
        G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1)) := by
      rw [IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext
      intro j
      have hs : m-G.weight j.1 < p*d+i*e := by
        have := hG j.1
        have := j.2
        rw [Nat.succ_mul] at h
        omega
      have hz := mixedPower_cutoff F G d e hF hG p i (m-G.weight j.1) hs
      have ht : 𝟙 (G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1) = 0 := by
        rw [← whiskerLeft_id, hz.eq_of_src (𝟙 _) 0, whiskerLeft_zero']
      rw [Category.id_comp, zero_comp, ← Category.comp_id (biproduct.π _ j), ht, comp_zero]
    exact IsZero.of_iso (isZero_zero _) (imageZero' (hsrc.eq_of_src (F.mixedGen G p i m) 0))

theorem mixedPower_landsIn (p i m : ℕ) : F.LandsIn (F.mixedPower G p i m).2 p := by
  induction i generalizing m with
  | zero => exact F.landsIn_self p m
  | succ i ih =>
    change image.ι (F.mixedGen G p i m) ≫ cokernel.π (F.power p m).2 = 0
    apply (cancel_epi (factorThruImage (F.mixedGen G p i m))).1
    rw [← Category.assoc, image.fac, comp_zero]
    apply biproduct.hom_ext'
    intro j
    rw [← Category.assoc, show biproduct.ι _ j ≫ F.mixedGen G p i m =
      (G.arrow j.1 ⊗ₘ (F.mixedPower G p i (m-G.weight j.1)).2) ≫
        S.mul (G.weight j.1) (m-G.weight j.1) ≫
        eqToHom (congrArg S.part (by have := j.2; omega)) from biproduct.ι_desc _ _, comp_zero]
    exact F.landsIn_eqToHom (by have := j.2; omega)
      (F.landsIn_tensor_left (G.arrow j.1) (ih (m-G.weight j.1)))

def mixedToPower (p i m : ℕ) : (F.mixedPower G p i m).1 ⟶ (F.power p m).1 := by
  have := F.power_mono p m
  exact Abelian.monoLift _ _ (F.mixedPower_landsIn G p i m)

@[reassoc (attr := simp)]
theorem mixedToPower_comp (p i m : ℕ) :
    F.mixedToPower G p i m ≫ (F.power p m).2 = (F.mixedPower G p i m).2 := by
  have := F.power_mono p m
  exact Abelian.monoLift_comp _ _ _

end HomogeneousFamily
end
end RationalCurves.JetAlgebra
