import RationalCurves.MinorInFrame

/-! Both directions of the comparison at every point on the
framed affine, including nonclosed and nonreduced test schemes. -/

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

open Value

include hs in
theorem detects (ha : IsAffineOpen A) (z : Z) (hz : z ∈ D) :
    ¬ IsZeroAt (cross j s q I J) z ↔
      minor h a q I J v ∉ (prime j ha z (l hz)).asHomogeneousIdeal := by
  let g := j ≫ (space L k (N+1)).hom
  let y := pullbackSectionsOn g L A D l (L.res a x)
  have hF : IsFrame (base j) D y := Cone.frame_on L l (h.restrict a)
  have ht := isFrame_framePow hF (size q)
  let w := pulledMinor h a q I J v j l
  have he : zeroAt ((doubleLine j q).res (le_top : D ≤ ⊤) (cross j s q I J)) z hz ↔
      zeroAt w z hz := by
    rw [local_cross h a q I J v j l s hs]
    exact (IsFrame.germ_moduleTensorSection_mem_maximalIdeal_smul_iff _
      ht hz (moduleTensorSection w (framePow y (size q)))).trans
        (IsFrame.germ_moduleTensorSection_mem_maximalIdeal_smul_iff _ ht hz w)
  rw [zeroAt_res,zeroAt_top] at he
  exact (not_congr he).trans (pulled_test h a q I J v j l ha z hz)

end Block
end
end RationalCurves.Ambient
