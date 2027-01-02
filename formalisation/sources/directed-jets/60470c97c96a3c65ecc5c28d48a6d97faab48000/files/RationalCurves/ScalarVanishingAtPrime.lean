import RationalCurves.BlockPrimeTest

/-! The affine centre of a homogeneous prime, detected by multiplying
a nonzero degree-m monomial by a degree-zero function. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600


open Value

theorem vanishing_scalar {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} (a : Γ(X,U))
    (s : Γ(M,U)) (z : X) (hz : z ∈ U) (h : z ∉ X.basicOpen a) :
    zeroAt (a • s) z hz := by
  have ha : X.presheaf.germ U z hz a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) :=
    (X.mem_basicOpen a z hz).not.mp h
  have t : M.presheaf.germ U z hz (a • s) =
      (X.presheaf.germ U z hz a) • (M.presheaf.germ U z hz s : M.stalk z) :=
    PresheafOfModules.germ_smul (R := X.presheaf) M.val z U hz a s
  unfold zeroAt
  rw [t]
  exact Submodule.smul_mem_smul ha Submodule.mem_top

namespace Block
variable {C Z : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U A : C.Opens} {x : Γ(L,U)} (h : IsFrame L U x) (a : A ≤ U)
  (j : Z ⟶ (space L k r).left) (ha : IsAffineOpen A)
  (z : Z) (hz : (j ≫ (space L k r).hom) z ∈ A)

include h a in
theorem centre (b : Γ(C,A)) (hb : (j ≫ (space L k r).hom) z ∉ C.basicOpen b) :
    (algebra L k r).sectionsUnitHom A b ∈ (prime j ha z hz).asHomogeneousIdeal := by
  let S := algebra L k r
  let U' := (space L k r).hom ⁻¹ᵁ A
  let p := prime j ha z hz
  obtain ⟨q,i,hi⟩ := some_word k r h a ha p
  let w := coeff h a q (fun _ => i)
  have hn : j z ∉ (space L k r).left.basicOpen (((space L k r).hom.app A).hom b) := by
    change j z ∉ (space L k r).left.basicOpen ((space L k r).hom.app A b)
    rw [← Scheme.preimage_basicOpen]
    exact hb
  have he := vanishing_scalar (((space L k r).hom.app A).hom b)
    (value h a q (fun _ => i)) (j z) hz hn
  have hv := section_at_prime S k.factorial ⟨A,ha⟩ (b • w)
    (j z) hz (some_degree k r h a ha p)
  rw [← Scheme.GradedQCAlgebra.sectionsUnitHom_mul_ofPiece,Hom.app_smul] at hv
  have ht : S.sectionsUnitHom A b * S.ofPiece A k.factorial w ∈ p.asHomogeneousIdeal :=
    Classical.byContradiction fun hn' => (hv.mpr hn') he
  refine (p.isPrime.mem_or_mem ht).resolve_right ?_
  unfold w
  rw [coeff_eq]
  exact hi

end Block
end
end RationalCurves.Ambient
