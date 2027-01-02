import RationalCurves.JetAlgebra.PowerFactorKernel

/-! The actual nested image/cokernel construction has the expected
section-level kernel on an affine open. Both numerator corrections are
retained: the next mixed power and the next pure high power. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι κ : Type}
  [Fintype ι] [Fintype κ] (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)

theorem mixedToDoubleFactor_zero_iff_sections
    (hF : ∀ j, (F.source j).IsQuasicoherent) (hG : ∀ j, (G.source j).IsQuasicoherent)
    (V : Y.affineOpens) (p i m : ℕ) (x : Γ((F.mixedPower G p i m).1,V.1)) :
    (F.mixedToDoubleFactor G p i m).app V.1 x = 0 ↔
      ∃ w : Γ((F.mixedPower G p (i+1) m).1,V.1),
      ∃ z : Γ((F.power (p+1) m).1,V.1),
        (F.mixedToPower G p i m).app V.1 x =
          (F.mixedToPower G p (i+1) m).app V.1 w + (F.powerStep p m).app V.1 z := by
  letI : ∀ n : ℕ, ((F.power n m).1).IsQuasicoherent := fun n => F.power_quasicoherent hF n m
  letI : (F.powerFactor p m).IsQuasicoherent := (isQuasicoherent_kernel (F.powerStep p m)).2
  letI : ∀ j : ℕ, ((F.mixedPower G p j m).1).IsQuasicoherent :=
    fun j => F.mixedPower_quasicoherent G hF hG p j m
  letI : ∀ j : ℕ, (F.innerPiece G p j m).IsQuasicoherent :=
    fun j => isQuasicoherent_image (F.mixedQuotientMap G p j m)
  let a₀ := F.mixedQuotientMap G p i m
  let a₁ := F.mixedQuotientMap G p (i+1) m
  let q := cokernel.π (F.powerStep p m)
  let r₀ := F.mixedToPower G p i m
  let r₁ := F.mixedToPower G p (i+1) m
  have hf₀ (y : Γ((F.mixedPower G p i m).1,V.1)) :
      (image.ι a₀).app V.1 ((factorThruImage a₀).app V.1 y) = q.app V.1 (r₀.app V.1 y) :=
    congrArg (fun φ => Hom.app φ V.1 y) (image.fac a₀)
  have hf₁ (y : Γ((F.mixedPower G p (i+1) m).1,V.1)) :
      (image.ι a₁).app V.1 ((factorThruImage a₁).app V.1 y) = q.app V.1 (r₁.app V.1 y) :=
    congrArg (fun φ => Hom.app φ V.1 y) (image.fac a₁)
  have hs (t : Γ(F.innerPiece G p (i+1) m,V.1)) :
      (image.ι a₀).app V.1 ((F.innerStep G p i m).app V.1 t) = (image.ι a₁).app V.1 t :=
    congrArg (fun φ => Hom.app φ V.1 t) (F.innerStep_comp G p i m)
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := (affine_cokernel_zero_iff (F.innerStep G p i m) V
      ((factorThruImage a₀).app V.1 x)).mp hx
    obtain ⟨w,hw⟩ := affine_image_sections_lift a₁ V t
    have hq : q.app V.1 (r₀.app V.1 x) = q.app V.1 (r₁.app V.1 w) :=
      (hf₀ x).symm.trans
        ((congrArg ((image.ι a₀).app V.1) ht.symm).trans
          ((hs t).trans ((congrArg ((image.ι a₁).app V.1) hw.symm).trans (hf₁ w))))
    have hz : q.app V.1 (r₀.app V.1 x-r₁.app V.1 w) = 0 := by
      rw [map_sub,hq,sub_self]
    obtain ⟨z,hz⟩ := (affine_cokernel_zero_iff (F.powerStep p m) V
      (r₀.app V.1 x-r₁.app V.1 w)).mp hz
    refine ⟨w,z,?_⟩
    rw [hz]
    abel
  · rintro ⟨w,z,he⟩
    have hz : q.app V.1 ((F.powerStep p m).app V.1 z) = 0 :=
      congrArg (fun φ => Hom.app φ V.1 z) (cokernel.condition (F.powerStep p m))
    have hq : q.app V.1 (r₀.app V.1 x) = q.app V.1 (r₁.app V.1 w) := by
      rw [he,map_add,hz,add_zero]
    have ht : (F.innerStep G p i m).app V.1 ((factorThruImage a₁).app V.1 w) =
        (factorThruImage a₀).app V.1 x := by
      apply mono_app_injective (image.ι a₀) V.1
      exact (hs _).trans ((hf₁ w).trans (hq.symm.trans (hf₀ x).symm))
    exact (affine_cokernel_zero_iff (F.innerStep G p i m) V
      ((factorThruImage a₀).app V.1 x)).mpr ⟨(factorThruImage a₁).app V.1 w,ht⟩

end HomogeneousFamily
end
end RationalCurves.JetAlgebra
