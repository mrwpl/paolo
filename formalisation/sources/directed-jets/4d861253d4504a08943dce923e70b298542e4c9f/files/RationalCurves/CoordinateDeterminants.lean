import RationalCurves.AffineDifferentials
import RationalCurves.RegularDistribution

/-! Determinants of the two systems of coordinate differentials.
Both commute with restrictions inside a trivializing open. -/

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Module Opposite
open RationalCurves.Pfaffian
universe u v
namespace RationalCurves.EtaleChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {X S : Scheme.{u}} {p : X ⟶ S} {V : X.Modules}
  {U B : X.Opens} {A : S.Opens} {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)}
  (G : BundleFrame (Omega p) U (Fin n)) (F : SplitFrame i U r)

def full (t : Fin n → Γ(X,U)) : Γ(X,U) :=
  (G.basis U le_rfl).det (Tangent.d p ∘ t)

def block (t : Fin n → Γ(X,U)) (s : Fin r ↪ Fin n) : Γ(X,U) :=
  (Pi.basisFun Γ(X,U) (Fin r)).det (fun j => restrictDirections F (Tangent.d p (t (s j))))

theorem full_matrix (t : Fin n → Γ(X,U)) :
    full G t = (Matrix.of (fun j => (G.basis U le_rfl).equivFun (Tangent.d p (t j)))).det := by
  rw [full, Basis.det_apply, ← Matrix.det_transpose]
  rfl

theorem d_res (h : B ≤ U) (x : Γ(X,U)) :
    (Omega p).res h (Tangent.d p x) = Tangent.d p ((restriction (X := X) h) x) :=
  ((Omega.universalDerivation p).d_map (X := op U) (homOfLE h).op x).symm

theorem full_res (h : B ≤ U) (t : Fin n → Γ(X,U)) :
    full (G.restrict h) (restriction h ∘ t) = restriction h (full G t) := by
  rw [full_matrix, full_matrix,RingHom.map_det]
  congr 1
  ext j k
  change (G.basis B h).repr (Tangent.d p (restriction h (t j))) k =
    restriction h ((G.basis U le_rfl).repr (Tangent.d p (t j)) k)
  rw [← d_res]
  exact G.coordinates le_rfl h _ k

theorem block_res (h : B ≤ U) (t : Fin n → Γ(X,U)) (s : Fin r ↪ Fin n) :
    block (F.restrict h) (restriction h ∘ t) s = restriction h (block F t s) := by
  rw [block,block,Pi.basisFun_det_apply,Pi.basisFun_det_apply,RingHom.map_det]
  congr 1
  ext j k
  change pair i (Tangent.d p (restriction h (t (s j)))) (F.fields.basis B h k) =
    restriction h (pair i (Tangent.d p (t (s j))) (F.fields.basis U le_rfl k))
  rw [← d_res, ← F.fields.compat le_rfl h, pair_res]

theorem good_minors {K : Type v} [Field K] (φ : Γ(X,U) →+* K)
    (a : U ≤ p ⁻¹ᵁ A) (hA : IsAffineOpen A) (hU : IsAffineOpen U) :
    ∃ (t : Fin n → Γ(X,U)) (s : Fin r ↪ Fin n), φ (full G t) ≠ 0 ∧ φ (block F t s) ≠ 0 := by
  let e := (G.basis U le_rfl).equivFun
  let q := (restrictDirections F).comp e.symm.toLinearMap
  have hq : Function.Surjective q := (directions_onto F).comp e.symm.surjective
  obtain ⟨t,s,h,k⟩ := choose_at φ _ (d_coordinates_span G a hA hU) q hq
  refine ⟨t,s,?_,?_⟩
  · rw [full_matrix]; exact h
  · rw [block,Pi.basisFun_det_apply]
    simpa only [q,e,Function.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using k

end
end RationalCurves.EtaleChart
