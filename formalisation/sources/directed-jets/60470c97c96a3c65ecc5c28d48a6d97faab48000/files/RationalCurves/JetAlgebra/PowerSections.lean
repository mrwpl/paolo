import RationalCurves.JetAlgebra.AffinePresentationSections
import RationalCurves.JetAlgebra.GeneratedPowerActions

/-! Actual affine section presentations of every recursively generated
power, using source frames and the canonical image epimorphism. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι : Type} [Fintype ι]
  (F : HomogeneousFamily S ι)

def powerSources (p m : ℕ) : F.active m → Y.Modules :=
  fun i => F.source i.1 ⊗ (F.power p (m-F.weight i.1)).1

theorem powerSources_quasicoherent (hF : ∀ i, (F.source i).IsQuasicoherent)
    (p m : ℕ) (i : F.active m) : (F.powerSources p m i).IsQuasicoherent := by
  letI := hF i.1
  letI := F.power_quasicoherent hF p (m-F.weight i.1)
  exact isQuasicoherent_tensorObj _ _

theorem powerGen_app_tensor (p m : ℕ) (i : F.active m) (V : Y.Opens)
    (a : Γ(F.source i.1,V)) (r : Γ((F.power p (m-F.weight i.1)).1,V)) :
    (F.powerGen p m).app V
      ((biproduct.ι (C := Y.Modules) (F.powerSources p m) i).app V
        (tensorSections (F.source i.1) (F.power p (m-F.weight i.1)).1 V a r)) =
      (eqToHom (congrArg S.part (Nat.add_sub_of_le i.2))).app V
        ((S.mul (F.weight i.1) (m-F.weight i.1)).app V
          (tensorSections (S.part (F.weight i.1)) (S.part (m-F.weight i.1)) V
            ((F.arrow i.1).app V a) ((F.power p (m-F.weight i.1)).2.app V r))) := by
  have e := congrArg (fun φ : F.source i.1 ⊗ (F.power p (m-F.weight i.1)).1 ⟶ S.part m =>
      φ.app V (tensorSections (F.source i.1) (F.power p (m-F.weight i.1)).1 V a r))
    (F.ι_powerGen p m i)
  simp only [Hom.comp_app,ConcreteCategory.comp_apply] at e
  erw [tensorHom_tensorSections] at e
  exact e

theorem power_sections_decompose (hF : ∀ i, (F.source i).IsQuasicoherent)
    (V : Y.affineOpens) (e : ∀ i, Γ(F.source i,V.1))
    (he : ∀ i, IsFrame (F.source i) V.1 (e i)) (p m : ℕ)
    (x : Γ((F.power (p+1) m).1,V.1)) :
    ∃ r : ∀ i : F.active m, Γ((F.power p (m-F.weight i.1)).1,V.1),
      (F.power (p+1) m).2.app V.1 x =
        (F.powerGen p m).app V.1
          (∑ i : F.active m, (biproduct.ι (C := Y.Modules) (F.powerSources p m) i).app V.1
            (tensorSections (F.source i.1) (F.power p (m-F.weight i.1)).1 V.1 (e i.1) (r i))) := by
  classical
  letI : ∀ i : F.active m, (F.source i.1 ⊗ (F.power p (m-F.weight i.1)).1).IsQuasicoherent :=
    F.powerSources_quasicoherent hF p m
  letI : (biproduct (C := Y.Modules)
      (fun i : F.active m => F.source i.1 ⊗ (F.power p (m-F.weight i.1)).1)).IsQuasicoherent :=
    isQuasicoherent_biproduct _ (fun _ => inferInstance)
  letI : (S.part m).IsQuasicoherent := S.quasicoherent m
  obtain ⟨v,hv⟩ := affine_image_sections_lift (F.powerGen p m) V x
  have H : ∀ i : F.active m,
      ∃ r : Γ((F.power p (m-F.weight i.1)).1,V.1),
        tensorSections (F.source i.1) (F.power p (m-F.weight i.1)).1 V.1 (e i.1) r =
          (biproduct.π (C := Y.Modules) (F.powerSources p m) i).app V.1 v := by
    intro i
    letI := hF i.1
    letI := F.power_quasicoherent hF p (m-F.weight i.1)
    exact affine_tensor_frame_sections V (he i.1) _
  choose r hr using H
  have hvdecomp : v = ∑ i : F.active m,
      (biproduct.ι (C := Y.Modules) (F.powerSources p m) i).app V.1
        (tensorSections (F.source i.1) (F.power p (m-F.weight i.1)).1 V.1 (e i.1) (r i)) := by
    rw [biproduct_sections_total (F.powerSources p m) V.1 v]
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg ((biproduct.ι (C := Y.Modules) (F.powerSources p m) i).app V.1) (hr i).symm
  refine ⟨r,?_⟩
  calc
    _ = (image.ι (F.powerGen p m)).app V.1 ((factorThruImage (F.powerGen p m)).app V.1 v) :=
      congrArg ((image.ι (F.powerGen p m)).app V.1) hv.symm
    _ = (F.powerGen p m).app V.1 v :=
      congrArg (fun φ => Hom.app φ V.1 v) (image.fac (F.powerGen p m))
    _ = _ := congrArg ((F.powerGen p m).app V.1) hvdecomp

end HomogeneousFamily
end
end RationalCurves.JetAlgebra
