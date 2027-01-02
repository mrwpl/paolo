import RationalCurves.JetAlgebra.AffineCokernelSections

/-! Actual zero criterion for the coherent pure-power filtration factor.
The affine cokernel kernel is exactly the next homogeneous ideal power. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (V : C.toScheme.affineOpens)
  {ι : Type} [Fintype ι] (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
  (e : ∀ j, Γ(F.source j,V.1))

theorem fullPowerFactor_zero_iff (hF : ∀ j, (F.source j).IsQuasicoherent)
    (he : ∀ j, IsFrame (F.source j) V.1 (e j)) (p m : ℕ)
    (x : Γ((F.power p m).1,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    (cokernel.π (F.powerStep p m)).app V.1 x = 0 ↔
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m ((F.power p m).2.app V.1 x) ∈
        (Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F e)))^(p+1) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let I : Ideal B := Ideal.span (Set.range (fullFamilyFrameGenerator X C f k V F e))
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m
  letI : ((F.power p m).1).IsQuasicoherent := F.power_quasicoherent hF p m
  letI : ((F.power (p+1) m).1).IsQuasicoherent := F.power_quasicoherent hF (p+1) m
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (affine_cokernel_zero_iff (F.powerStep p m) V x).mp hx
    have hi := congrArg (fun φ => Hom.app φ V.1 y) (F.powerStep_comp p m)
    have hinc : (F.power p m).2.app V.1 x = (F.power (p+1) m).2.app V.1 y :=
      (congrArg ((F.power p m).2.app V.1) hy.symm).trans hi
    exact Eq.mpr (congrArg (fun z : B => z ∈ I^(p+1)) (congrArg js hinc))
      (fullPowerSection_mem_ideal X C f k V F e hF he (p+1) m y)
  · intro hx
    obtain ⟨y,hy⟩ := fullPowerSection_lift_ideal X C f k V F e (p+1) m
      ((F.power p m).2.app V.1 x) hx
    have hstep : (F.powerStep p m).app V.1 y = x := by
      letI := F.power_mono p m
      apply mono_app_injective (F.power p m).2 V.1
      exact (congrArg (fun φ => Hom.app φ V.1 y) (F.powerStep_comp p m)).trans hy
    exact (affine_cokernel_zero_iff (F.powerStep p m) V x).mpr ⟨y,hstep⟩

end
end RationalCurves.JetAlgebra
