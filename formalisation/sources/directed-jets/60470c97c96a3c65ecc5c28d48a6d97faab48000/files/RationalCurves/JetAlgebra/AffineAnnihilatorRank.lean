import RationalCurves.JetAlgebra.CoherentRank
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.QuasicoherentStalkIsLocalizedModule

/-! A nonzero affine base function annihilating all sections of a
quasi-coherent sheaf makes its actual generic stalk zero. The proof uses
the pinned stalk-as-localization theorem (Stacks 01I8), not an assumed
generic-stalk/base-change dictionary. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem coherentRank_zero_of_affine_annihilator {Y : Scheme.{u}} [IsIntegral Y]
    (F : Y.Modules) [F.IsQuasicoherent] (V : Y.affineOpens)
    (hV : Nonempty V.1) (a : Γ(Y,V.1)) (ha : a ≠ 0)
    (hkill : ∀ s : Γ(F,V.1), a • s = 0) : coherentRank F = 0 := by
  let η := genericPoint Y
  have hη : η ∈ V.1 := ((genericPoint_spec Y).mem_open_set_iff V.1.isOpen).mpr
    (by simpa using hV)
  letI := F.stalkModuleSections V.1 η hη
  let g := F.germₗ V.1 η hη
  let P := (V.2.primeIdealOf ⟨η,hη⟩).asIdeal.primeCompl
  letI := F.isLocalizedModule_germₗ_of_isQuasicoherent V.1 η hη V.2
  have haη : Y.presheaf.germ V.1 η hη a ≠ 0 := by
    intro hz
    exact ha (germ_injective_of_isIntegral Y η hη (hz.trans (map_zero _).symm))
  have hg : ∀ s : Γ(F,V.1), g s = 0 := by
    intro s
    have he : Y.presheaf.germ V.1 η hη a • F.presheaf.germ V.1 η hη s = 0 :=
      (PresheafOfModules.germ_smul (R := Y.presheaf) F.val η V.1 hη a s).symm.trans
        ((congrArg (F.presheaf.germ V.1 η hη) (hkill s)).trans (map_zero _))
    exact (smul_eq_zero.mp he).resolve_left haη
  have hz : ∀ z : F.presheaf.stalk η, z = 0 := by
    intro z
    obtain ⟨⟨s,t⟩,hst⟩ := IsLocalizedModule.surj P g z
    have hu := IsLocalizedModule.map_units g t
    rw [Module.End.isUnit_iff] at hu
    apply hu.1
    change (t : Γ(Y,V.1)) • z = (t : Γ(Y,V.1)) • (0 : F.presheaf.stalk η)
    have he : (t : Γ(Y,V.1)) • z = g s := by
      simpa only [Submonoid.smul_def] using hst
    exact he.trans ((hg s).trans (smul_zero (t : Γ(Y,V.1))).symm)
  letI : Subsingleton (F.presheaf.stalk η) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  change Module.finrank Y.functionField (F.presheaf.stalk η) = 0
  exact Module.finrank_zero_of_subsingleton

end
end RationalCurves.JetAlgebra
