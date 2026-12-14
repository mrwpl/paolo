import DelPezzo.GeneralPositionOpenRank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.ResidueField

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial

universe u v w z
namespace DelPezzo.PlaneConfiguration
noncomputable section

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J] [DecidableEq J]

/-- Over an infinite ground field, a left multiplier with ground-field entries
detects full column rank even if the original matrix has entries in an extension. -/
theorem exists_ground_left_multiplier {k : Type u} [Field k] [Infinite k]
    {K : Type z} [Field K] (f : k →+* K) (N : Matrix I J K)
    (hN : Function.Injective N.mulVec) :
    ∃ L : Matrix J I k, (L.map f * N).det ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ := (Matrix.toLin' N).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hN)
  let B : Matrix J I K := LinearMap.toMatrix' g
  have inv : B * N = 1 := by
    simpa only [B, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
      using congrArg (fun h : (J → K) →ₗ[K] (J → K) => LinearMap.toMatrix' h) hg
  let R := MvPolynomial (J × I) K
  let V : Matrix J I R := fun j i => X (j, i)
  let P : R := (V * N.map (C : K →+* R)).det
  let rows (v : J × I → K) : Matrix J I K := fun j i => v (j, i)
  have specialize (v : J × I → K) : eval v P = (rows v * N).det := by
    rw [show P = (V * N.map (C : K →+* R)).det from rfl, RingHom.map_det]
    change ((V * N.map (C : K →+* R)).map (eval v)).det = (rows v * N).det
    have vars : V.map (eval v) = rows v := by
      ext j i
      exact eval_X (f := v) (j, i)
    have const : (N.map (C : K →+* R)).map (eval v) = N := by
      ext i j
      exact eval_C (f := v) (N i j)
    rw [Matrix.map_mul, vars, const]
  by_contra! hzero
  have van : P = 0 := by
    apply MvPolynomial.funext_set (fun _ : J × I => Set.range (f : k → K))
      (fun _ => Set.infinite_range_of_injective f.injective)
    intro v hv
    have lift : ∀ p : J × I, ∃ b : k, f b = v p := fun p => hv p (Set.mem_univ _)
    choose b hb using lift
    let L : Matrix J I k := fun j i => b (j, i)
    have evalL : L.map f = rows v := by
      ext j i
      exact hb (j, i)
    rw [map_zero, specialize, ← evalL]
    exact hzero L
  have test := specialize (fun p => B p.1 p.2)
  change eval _ P = (B * N).det at test
  rw [van, map_zero, inv, Matrix.det_one] at test
  exact zero_ne_one test

/-- Membership at any scheme point tests the matrix on its actual residue field.
The rank locus therefore includes nonclosed points with the expected linear meaning. -/
theorem mem_injectiveRankOpen_iff_residue {k : Type u} [Field k] [Infinite k]
    {W : Scheme.{u}} (s : W ⟶ base k) (M : Matrix I J Γ(W, ⊤)) (x : W) :
    x ∈ injectiveRankOpen s M ↔ Function.Injective (M.map (W.Γevaluation x).hom).mulVec := by
  classical
  let e := (W.Γevaluation x).hom
  let f := e.comp (coefficients s)
  let N := M.map e
  have value (L : Matrix J I k) : e (L.map (coefficients s) * M).det = (L.map f * N).det := by
    rw [RingHom.map_det]
    change ((L.map (coefficients s) * M).map e).det = (L.map f * N).det
    have mapped : (L.map (coefficients s)).map e = L.map f := by
      ext j i
      rfl
    simp only [Matrix.map_mul, mapped, N]
  change x ∈ (⨆ L : Matrix J I k, W.basicOpen ((L.map (coefficients s) * M).det)) ↔
    Function.Injective N.mulVec
  rw [Opens.mem_iSup]
  constructor
  · rintro ⟨L, hL⟩ a b hab
    have nd : e (L.map (coefficients s) * M).det ≠ 0 :=
      (W.evaluation_ne_zero_iff_mem_basicOpen x (show x ∈ (⊤ : W.Opens) from trivial) _).2 hL
    rw [value] at nd
    apply Matrix.mulVec_injective_of_det_ne_zero nd
    simpa only [← Matrix.mulVec_mulVec] using congrArg (L.map f).mulVec hab
  · intro hinj
    obtain ⟨L, hn⟩ := exists_ground_left_multiplier f N hinj
    refine ⟨L, (W.evaluation_ne_zero_iff_mem_basicOpen x (show x ∈ (⊤ : W.Opens) from trivial) _).1 ?_⟩
    change e (L.map (coefficients s) * M).det ≠ 0
    exact (value L).symm ▸ hn

end
end DelPezzo.PlaneConfiguration
