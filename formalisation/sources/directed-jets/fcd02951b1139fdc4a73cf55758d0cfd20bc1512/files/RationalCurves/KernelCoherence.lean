import RationalCurves.AmbientKernel
import RationalCurves.DualEmbedding
import RationalCurves.TwistedGeneration
import MiyaokaMori.AlgebraicGeometry.Modules.OmegaFiniteType
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.LineBundleTensorPower
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.ModulesBiproductLocallyFree
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.LocallyFreeQuasicoherent
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.SheafDualLocallyFree
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.AffinePushforwardQuasicoherent
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.Stacks01ic
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.Stacks01y1
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks01pu

/-! A presentation by twists suffices even when the distribution is singular.
Precomposing functionals by an epimorphism embeds their sheaf into a
locally free dual. Its pushforward tests exactly the same kernel. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {Y P S : Scheme.{u}}

theorem dual_factor (A : Y.Modules) [A.IsLineBundle] (hA : IsAmple A)
    (V : Y.Modules) [V.IsCoherent] :
    ∃ (D : Y.Modules) (_ : D.IsLocallyFree) (g : dualSheaf V ⟶ D), Mono g := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  have : V.IsFiniteType := IsCoherent.finiteType
  obtain ⟨n, _, r, π, hπ⟩ := hA.exists_epi_biproduct_zpow_neg A V
  have : (A ^ (-(n : ℤ))).IsLineBundle := by
    cases n with
    | zero => exact moduleTensorPower_isLineBundle A 0
    | succ n => exact moduleNegativePower_isLineBundle A (n + 1)
  let E := biproduct (fun _ : Fin r => A ^ (-(n : ℤ)))
  have : E.IsFiniteType := by unfold E; infer_instance
  have : E.IsLocallyFree := by unfold E; infer_instance
  exact ⟨dual E, isLocallyFree_dual' E, dualSheafMap π ≫ (dualSheafIsoOld E).hom, by
    have := dual_mono π
    exact mono_comp _ _⟩

theorem kernel_coherent [IsLocallyNoetherian P]
    (j : Y ⟶ P) [IsClosedImmersion j] (L : P.Modules) [L.IsLineBundle] (hL : IsAmple L)
    {M : P.Modules} [M.IsCoherent] {V : Y.Modules} [V.IsCoherent]
    (f : M ⟶ (pushforward j).obj (dualSheaf V)) : (kernel f).IsCoherent := by
  obtain ⟨D, hD, g, hg⟩ := dual_factor _ (hL.pullback_of_isClosedImmersion j L) V
  have : D.IsQuasicoherent := isQuasicoherent_of_isLocallyFree D
  have : ((pushforward j).obj D).IsQuasicoherent :=
    AffinePushforwardAux.isQuasicoherent_pushforward_of_isAffineHom j D
  have : M.IsQuasicoherent := IsCoherent.quasicoherent
  let b := (pushforward j).map g
  have : Mono b := by unfold b; infer_instance
  have : (kernel f).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent P.ringCatSheaf).prop_of_iso
      (kernelCompMono f b) (isQuasicoherent_kernel (f ≫ b)).1
  exact isCoherent_of_mono (kernel.ι f)

theorem coherent [IsLocallyNoetherian P]
    (p : P ⟶ S) [LocallyOfFiniteType p] (q : Y ⟶ S) (j : Y ⟶ P) [IsClosedImmersion j]
    (hj : j ≫ p = q) (L : P.Modules) [L.IsLineBundle] (hL : IsAmple L)
    {V : Y.Modules} [V.IsCoherent] (i : V ⟶ dualSheaf (Omega q)) :
    (ambientKernel p q j hj i).IsCoherent := by
  have : (Omega p).IsCoherent := ⟨Omega_isQuasicoherent p, Omega_isFiniteType p⟩
  exact kernel_coherent j L hL _

end
end RationalCurves.Pfaffian
