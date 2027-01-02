import RationalCurves.JetAlgebra.PowerIdealLift
import RationalCurves.JetAlgebra.MixedPowers

/-! Affine section presentations of the actual mixed product powers. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι κ : Type}
  [Fintype ι] [Fintype κ] (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)

def mixedSources (p i m : ℕ) : G.active m → Y.Modules :=
  fun j => G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1

theorem mixedSources_quasicoherent (hF : ∀ j, (F.source j).IsQuasicoherent)
    (hG : ∀ j, (G.source j).IsQuasicoherent) (p i m : ℕ) (j : G.active m) :
    (F.mixedSources G p i m j).IsQuasicoherent := by
  letI := hG j.1
  letI := F.mixedPower_quasicoherent G hF hG p i (m-G.weight j.1)
  exact isQuasicoherent_tensorObj _ _

theorem mixedGen_app_tensor (p i m : ℕ) (j : G.active m) (V : Y.Opens)
    (a : Γ(G.source j.1,V)) (r : Γ((F.mixedPower G p i (m-G.weight j.1)).1,V)) :
    (F.mixedGen G p i m).app V
      ((biproduct.ι (C := Y.Modules) (F.mixedSources G p i m) j).app V
        (tensorSections (G.source j.1) (F.mixedPower G p i (m-G.weight j.1)).1 V a r)) =
      (eqToHom (congrArg S.part (Nat.add_sub_of_le j.2))).app V
        ((S.mul (G.weight j.1) (m-G.weight j.1)).app V
          (tensorSections (S.part (G.weight j.1)) (S.part (m-G.weight j.1)) V
            ((G.arrow j.1).app V a) ((F.mixedPower G p i (m-G.weight j.1)).2.app V r))) := by
  have hgen : biproduct.ι (C := Y.Modules) (F.mixedSources G p i m) j ≫ F.mixedGen G p i m =
      (G.arrow j.1 ⊗ₘ (F.mixedPower G p i (m-G.weight j.1)).2) ≫
        S.mul (G.weight j.1) (m-G.weight j.1) ≫
        eqToHom (congrArg S.part (Nat.add_sub_of_le j.2)) := biproduct.ι_desc _ _
  have h := congrArg (fun φ : G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1 ⟶ S.part m =>
      φ.app V (tensorSections (G.source j.1) (F.mixedPower G p i (m-G.weight j.1)).1 V a r)) hgen
  simp only [Hom.comp_app,ConcreteCategory.comp_apply] at h
  erw [tensorHom_tensorSections] at h
  exact h

theorem mixed_sections_decompose (hF : ∀ j, (F.source j).IsQuasicoherent)
    (hG : ∀ j, (G.source j).IsQuasicoherent) (V : Y.affineOpens)
    (e : ∀ j, Γ(G.source j,V.1)) (he : ∀ j, IsFrame (G.source j) V.1 (e j))
    (p i m : ℕ) (x : Γ((F.mixedPower G p (i+1) m).1,V.1)) :
    ∃ r : ∀ j : G.active m, Γ((F.mixedPower G p i (m-G.weight j.1)).1,V.1),
      (F.mixedPower G p (i+1) m).2.app V.1 x =
        (F.mixedGen G p i m).app V.1
          (∑ j : G.active m, (biproduct.ι (C := Y.Modules) (F.mixedSources G p i m) j).app V.1
            (tensorSections (G.source j.1) (F.mixedPower G p i (m-G.weight j.1)).1 V.1 (e j.1) (r j))) := by
  classical
  letI : ∀ j : G.active m,
      (G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1).IsQuasicoherent :=
    F.mixedSources_quasicoherent G hF hG p i m
  letI : (biproduct (C := Y.Modules)
      (fun j : G.active m => G.source j.1 ⊗ (F.mixedPower G p i (m-G.weight j.1)).1)).IsQuasicoherent :=
    isQuasicoherent_biproduct _ (fun _ => inferInstance)
  letI : (S.part m).IsQuasicoherent := S.quasicoherent m
  obtain ⟨v,hv⟩ := affine_image_sections_lift (F.mixedGen G p i m) V x
  have H : ∀ j : G.active m,
      ∃ r : Γ((F.mixedPower G p i (m-G.weight j.1)).1,V.1),
        tensorSections (G.source j.1) (F.mixedPower G p i (m-G.weight j.1)).1 V.1 (e j.1) r =
          (biproduct.π (C := Y.Modules) (F.mixedSources G p i m) j).app V.1 v := by
    intro j
    letI := hG j.1
    letI := F.mixedPower_quasicoherent G hF hG p i (m-G.weight j.1)
    exact affine_tensor_frame_sections V (he j.1) _
  choose r hr using H
  have hvdecomp : v = ∑ j : G.active m,
      (biproduct.ι (C := Y.Modules) (F.mixedSources G p i m) j).app V.1
        (tensorSections (G.source j.1) (F.mixedPower G p i (m-G.weight j.1)).1 V.1 (e j.1) (r j)) := by
    rw [biproduct_sections_total (F.mixedSources G p i m) V.1 v]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg ((biproduct.ι (C := Y.Modules) (F.mixedSources G p i m) j).app V.1) (hr j).symm
  refine ⟨r,?_⟩
  calc
    _ = (image.ι (F.mixedGen G p i m)).app V.1 ((factorThruImage (F.mixedGen G p i m)).app V.1 v) :=
      congrArg ((image.ι (F.mixedGen G p i m)).app V.1) hv.symm
    _ = (F.mixedGen G p i m).app V.1 v :=
      congrArg (fun φ => Hom.app φ V.1 v) (image.fac (F.mixedGen G p i m))
    _ = _ := congrArg ((F.mixedGen G p i m).app V.1) hvdecomp

end HomogeneousFamily
end
end RationalCurves.JetAlgebra
