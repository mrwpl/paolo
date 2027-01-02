import RationalCurves.OrderedSeedFormula
import RationalCurves.MinorEvaluation

/-! On a framed open the block difference is the pulled homogeneous
minor times two copies of the same nonvanishing tensor frame. -/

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

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k N : ℕ}
  {U A : C.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I J : Fin (size q) → Fin (N+1)) (v : Fin (N+1) → Γ(C,A))
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k (N+1)).left) {D : Z.Opens}
    (l : D ≤ (j ≫ (space L k (N+1)).hom) ⁻¹ᵁ A)
variable (s : Fin (N+1) → Γ(base j,⊤))
    (hs : ∀ i, (base j).res (le_top : D ≤ ⊤) (s i) =
      ((j ≫ (space L k (N+1)).hom).appLE A D l).hom (v i) •
       pullbackSectionsOn (j ≫ (space L k (N+1)).hom) L A D l (L.res a x))

include hs in
theorem local_cross :
    (doubleLine j q).res (le_top : D ≤ ⊤) (cross j s q I J) =
    let t := framePow (pullbackSectionsOn (j ≫ (space L k (N+1)).hom) L A D l (L.res a x)) (size q)
    moduleTensorSection (moduleTensorSection (pulledMinor h a q I J v j l) t) t := by
  let g := j ≫ (space L k (N+1)).hom
  let y := pullbackSectionsOn g L A D l (L.res a x)
  let σ := (g.appLE A D l).hom
  let t := framePow y (size q)
  have eq (H : Fin (size q) → Fin (N+1)) :
      (tensorPow (base j) (size q)).res (le_top : D ≤ ⊤) (seed j s q H) =
      σ (∏ i, v (H i)) • t :=
    seed_eval s σ v y hs (size q) H
  have te (H : Fin (size q) → Fin (N+1)) :
      (line q j).res (le_top : D ≤ ⊤) (component q H j) =
        moduleTensorSection (entry h a q H j l) t := component_on h a q H j l
  dsimp only
  unfold cross doubleLine
  rw [res_diff,Fibre.tensor_res,Fibre.tensor_res,te I,te J,eq I,eq J,pulled_eq,
    moduleTensorSection_sub_left,moduleTensorSection_sub_left]
  simp only [moduleTensorSection_smul_left,moduleTensorSection_smul_right] <;> rfl

end Block
end
end RationalCurves.Ambient
