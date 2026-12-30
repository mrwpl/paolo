import RationalCurves.ConeJetFamily
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.ProjectiveFactorEquationVanishes
import MiyaokaMori.AlgebraicGeometry.Modules.FramePowIsFrame

/-! In a frame, the equation as a section of the tensor power vanishes
exactly when the ordinary homogeneous polynomial vanishes. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open ProjectiveFactorEquationVanishes
variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of K))]
  {L : Y.Modules} [L.IsLineBundle] {N n : ℕ} {U : Y.Opens}

theorem constant_monomial (e : Γ(L,U)) (m : ℕ) (i : Fin m → Fin (N+1)) :
    monomialOn L U (fun _ => e) m i = framePow e m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [monomialOn,ih,framePow_succ]

theorem coeff_eval (F : MvPolynomial (Fin (N+1)) K) (hF : F.IsHomogeneous n)
    (x : Fin (N+1) → Γ(L,⊤)) {e : Γ(L,U)} (v : Fin (N+1) → Γ(Y,U))
    (h : ∀ j, L.res le_top (x j) = v j • e) :
    (tensorPow L n).res (le_top : U ≤ ⊤) (evalHomogeneousAtSections L F hF x) =
      MvPolynomial.eval₂Hom (fieldOn K U) v F • framePow e n := by
  refine (res_evalHomogeneousAtSections L F hF x U e v h).trans ?_
  rw [constant_monomial]
  rfl

theorem eval_zero_iff (F : MvPolynomial (Fin (N+1)) K) (hF : F.IsHomogeneous n)
    (x : Fin (N+1) → Γ(L,⊤)) {e : Γ(L,⊤)} (he : IsFrame L ⊤ e)
    (v : Fin (N+1) → Γ(Y,⊤)) (h : ∀ j, x j = v j • e) :
    evalHomogeneousAtSections L F hF x = 0 ↔ MvPolynomial.eval₂Hom (fieldOn K ⊤) v F = 0 := by
  have t := coeff_eval F hF x (e := e) v (fun j => by rw [res_self,h])
  rw [res_self] at t
  have hi := (isFrame_framePow he n ⊤ le_rfl).1
  rw [res_self] at hi
  rw [t]
  exact ⟨fun e' => hi (e'.trans (zero_smul _ _).symm),fun e' => by rw [e',zero_smul]⟩

end Cone
end
end RationalCurves
