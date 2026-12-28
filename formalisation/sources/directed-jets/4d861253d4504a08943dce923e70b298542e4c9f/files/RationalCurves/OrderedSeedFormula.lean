import RationalCurves.Nonradiality

/-! Evaluate an ordered seed power in a frame on an arbitrary open. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

open ProjectiveFactorEquationVanishes
namespace Block

variable {Z : Scheme.{u}} {L : Z.Modules} {N : ℕ} (s : Fin (N+1) → Γ(L,⊤))
  {U : Z.Opens}

theorem seed_res (U : Z.Opens) (p : ℕ) (I : Fin p → Fin (N+1)) :
    (tensorPow L p).res (le_top : U ≤ ⊤) (monomialOn L ⊤ s p I) =
      monomialOn L U (fun j => L.res le_top (s j)) p I := by
  induction p with
  | zero => exact map_one (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  | succ p ih =>
    rw [monomialOn,monomialOn]
    exact (Fibre.tensor_res (le_top : U ≤ ⊤) _ _).trans (by rw [ih])

variable [L.IsLineBundle] in
theorem seed_eval {B : Type u} [CommRing B] (σ : B →+* Γ(Z,U))
    (v : Fin (N+1) → B) (e : Γ(L,U)) (hv : ∀ i, L.res le_top (s i) = σ (v i) • e)
    (p : ℕ) (I : Fin p → Fin (N+1)) :
    (tensorPow L p).res (le_top : U ≤ ⊤) (monomialOn L ⊤ s p I) =
      σ (∏ t, v (I t)) • framePow e p := by
  rw [seed_res,funext hv,monomialOn_smul L U (fun i => σ (v i)) e,
    Cone.constant_monomial,map_prod]

theorem res_diff {M : Z.Modules} (a b : Γ(M,⊤)) (U : Z.Opens) :
    M.res (le_top : U ≤ ⊤) (a - b) =
      M.res le_top a - M.res le_top b :=
  map_sub (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a b

end Block
end
end RationalCurves.Ambient
