import DelPezzo.GeneralPositionOpenProposal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u v w

namespace DelPezzo.PlaneConfiguration

noncomputable section

variable {k : Type u} [Field k] {W : Scheme.{u}}

/-- Constants in the global sections of a scheme over the ground field. -/
def coefficients (s : W ⟶ base k) : k →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appTop).hom

/-- Evaluation of actual global functions at a ground-field-valued point. -/
def pointEval (t : base k ⟶ W) : Γ(W, ⊤) →+* k :=
  (t.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom

theorem pointEval_coefficients (s : W ⟶ base k) (t : base k ⟶ W)
    (ht : t ≫ s = 𝟙 _) (x : k) : pointEval t (coefficients s x) = x := by
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  have h : (e.inv ≫ s.appTop) ≫ t.appTop ≫ e.hom = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc s.appTop t.appTop, ← Scheme.Hom.comp_appTop,
      ht, Scheme.Hom.id_appTop, Category.id_comp, e.inv_hom_id]
  exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f x) h

theorem mem_basicOpen_iff_pointEval_ne_zero (t : base k ⟶ W) (a : Γ(W, ⊤)) :
    t (IsLocalRing.closedPoint k) ∈ W.basicOpen a ↔ pointEval t a ≠ 0 := by
  change IsLocalRing.closedPoint k ∈ t ⁻¹ᵁ W.basicOpen a ↔ _
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine']
  change pointEval t a ∉ IsLocalRing.maximalIdeal k ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J] [DecidableEq J]

/-- An open cut out by determinants of all constant left multiples of the matrix.
Each basic open is defined on the scheme, including its nonclosed points. -/
def injectiveRankOpen (s : W ⟶ base k) (M : Matrix I J Γ(W, ⊤)) : W.Opens :=
  ⨆ L : Matrix J I k, W.basicOpen ((L.map (coefficients s) * M).det)

theorem mem_injectiveRankOpen (s : W ⟶ base k) (M : Matrix I J Γ(W, ⊤))
    (t : base k ⟶ W) (ht : t ≫ s = 𝟙 _) :
    t (IsLocalRing.closedPoint k) ∈ injectiveRankOpen s M ↔
      Function.Injective (M.map (pointEval t)).mulVec := by
  classical
  let N := M.map (pointEval t)
  have value (L : Matrix J I k) :
      pointEval t (L.map (coefficients s) * M).det = (L * N).det := by
    rw [RingHom.map_det]
    change ((L.map (coefficients s) * M).map (pointEval t)).det = (L * N).det
    rw [Matrix.map_mul]
    have hl : (L.map (coefficients s)).map (pointEval t) = L := by
      ext i j
      exact pointEval_coefficients s t ht _
    rw [hl]
  change t (IsLocalRing.closedPoint k) ∈ (⨆ L : Matrix J I k,
    W.basicOpen ((L.map (coefficients s) * M).det)) ↔ Function.Injective N.mulVec
  rw [Opens.mem_iSup]
  constructor
  · rintro ⟨L, hL⟩ x y hxy
    have hd := (mem_basicOpen_iff_pointEval_ne_zero t _).1 hL
    rw [value L] at hd
    apply Matrix.mulVec_injective_of_det_ne_zero hd
    simpa only [← Matrix.mulVec_mulVec] using congrArg L.mulVec hxy
  · intro hN
    obtain ⟨g, hg⟩ := (Matrix.toLin' N).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hN)
    refine ⟨LinearMap.toMatrix' g, (mem_basicOpen_iff_pointEval_ne_zero t _).2 ?_⟩
    rw [value]
    have hinv : LinearMap.toMatrix' g * N = 1 := by
      simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
        using congrArg (fun f : (J → k) →ₗ[k] (J → k) => LinearMap.toMatrix' f) hg
    rw [hinv, Matrix.det_one]
    exact one_ne_zero

end

end DelPezzo.PlaneConfiguration
