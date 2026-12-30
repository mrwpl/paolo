import RationalCurves.EvaluateAtPrime
import RationalCurves.BlockCoordinateCover
import RationalCurves.TensorEntryComparison
import MiyaokaMori.AlgebraicGeometry.Modules.TensorFrameGermCriterion

/-! The fibre of a component on a test scheme is nonzero exactly
when its ordered monomial avoids the homogeneous prime. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

open Value
namespace Block
variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (size q) → Fin r)
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k r).left) {D E : Z.Opens}
    (l : D ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ A)

theorem component_zero (z : Z) (hz : z ∈ D) :
    zeroAt (component q I j) z trivial ↔ zeroAt (entry h a q I j l) z hz := by
  let g := j ≫ (space L k r).hom
  let t := pullbackSectionsOn g L A D l (L.res a x)
  have ht : IsFrame ((Scheme.Modules.pullback g).obj L) D t := Cone.frame_on L l (h.restrict a)
  rw [← zeroAt_res (component q I j) (le_top : D ≤ ⊤) z hz,component_on h a q I j l]
  exact IsFrame.germ_moduleTensorSection_mem_maximalIdeal_smul_iff _
    (isFrame_framePow ht (size q)) hz (entry h a q I j l)

variable (ha : IsAffineOpen A) (z : Z) (hz : (j ≫ (space L k r).hom) z ∈ A)

def prime : Proj ((algebra L k r).sectionsGrading A) :=
  (Scheme.relativeProj.affineIso (algebra L k r) ⟨A,ha⟩).hom ⟨j z,hz⟩

include h a in
theorem entry_prime (hz' : z ∈ D) :
    ¬ zeroAt (entry h a q I j l) z hz' ↔
      word h a q I ∉ (prime j ha z hz).asHomogeneousIdeal := by
  have hp := section_at_prime (algebra L k r) k.factorial ⟨A,ha⟩ (coeff h a q I)
    (j z) hz (some_degree k r h a ha (prime j ha z hz))
  rw [coeff_eq] at hp
  exact (not_congr (zeroAt_pull j (value h a q I) z l hz')).trans hp

theorem component_prime :
    ¬ IsZeroAt (component q I j) z ↔
      word h a q I ∉ (prime j ha z hz).asHomogeneousIdeal :=
  (not_congr (component_zero h a q I j le_rfl z hz)).trans
    (entry_prime h a q I j le_rfl ha z hz hz)

include h a ha hz in
theorem some_component :
    ∃ (q : Fin k) (b : Fin r), ¬ IsZeroAt (component q (fun _ => b) j) z := by
  obtain ⟨q,i,hi⟩ := some_word k r h a ha (prime j ha z hz)
  exact ⟨q,i,(component_prime h a q _ j ha z hz).mpr hi⟩

theorem pure_nonvanish (z : Z) :
    ∃ (q : Fin k) (b : Fin r), ¬ IsZeroAt (component q (fun _ => b) j) z := by
  obtain ⟨V,hV,_,hz',s,hs⟩ := exists_affine_frame_le L (p := (j ≫ (space L k r).hom) z)
    (U := ⊤) trivial
  exact some_component hs le_rfl j hV z hz'

end Block
end
end RationalCurves.Ambient
