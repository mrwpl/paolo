import FanoThreefolds.NativeGenusBoundVariation
import FanoThreefolds.NativeGenusBoundConicScheme

/-! A perturbation acts on the affine chart after division by the
perturbed pivot. On the ideal of the curve the change of denominator
disappears. The motion specializes to the specified first-order mark. -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericLine Projection
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable {k : Type u} [Field k] {n : ℕ} {Y T : Scheme.{u}}

section Scale

variable (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (a : Fin (n+1))
    (M : Fin (n+1) → One k n)

private def raw (i : Fin (n+1)) : Inf (chart g a) :=
  (coordRatio g a i,normalized g a (M i).val)

private def scale : Inf (chart g a) := (1,-normalized g a (M a).val)

private def scaled (i : Fin (n+1)) : Inf (chart g a) := scale g a M * raw g a M i

private theorem pivot : scaled g a M a = 1 := by
  apply TrivSqZeroExt.ext
  · change 1 * coordRatio g a a = 1
    rw [normalized_self,one_mul]
  · rw [scaled,inf_mul]
    change 1 * normalized g a (M a).val + coordRatio g a a * -normalized g a (M a).val = 0
    rw [normalized_self,one_mul,one_mul,add_neg_cancel]

private theorem raw_value (G : MvPolynomial (Fin (n+1)) k) :
    letI := chartAlgebra g a
    aeval (raw g a M) G =
      infPair (normalized g a G) (normalized g a (variation M G)) := by
  letI := chartAlgebra g a
  let π := TrivSqZeroExt.fstHom k (chart g a) (chart g a)
  apply TrivSqZeroExt.ext
  · change π (aeval (raw g a M) G) = normalized g a G
    rw [comp_aeval_apply]
    exact evaluate_ratios g a G
  · change (aeval (raw g a M) G).snd = normalized g a (variation M G)
    rw [← evaluate_ratios,variation_eval]
    have eq : (fun i => infPair (coordRatio g a i) (aeval (coordRatio g a) (M i).val)) =
        raw g a M := by
      funext i
      rw [evaluate_ratios]
      rfl
    rw [eq]

private theorem scaled_value {d : ℕ} (G : polyGrading k n d) :
    letI := chartAlgebra g a
    aeval (scaled g a M) G.val =
      (scale g a M)^d * infPair (normalized g a G.val) (normalized g a (variation M G.val)) := by
  letI := chartAlgebra g a
  exact (Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
    (algebraMap k (Inf (chart g a))) (raw g a M) (scale g a M) G.property).trans
      (congrArg ((scale g a M)^d * ·) (raw_value g a M G.val))

private theorem scaled_reduction (G : MvPolynomial (Fin (n+1)) k) :
    letI := chartAlgebra g a
    (aeval (scaled g a M) G).fst = normalized g a G := by
  letI := chartAlgebra g a
  let π := TrivSqZeroExt.fstHom k (chart g a) (chart g a)
  have eq : (fun i => π (scaled g a M i)) = coordRatio g a := by
    funext i
    exact one_mul _
  change π (aeval (scaled g a M) G) = _
  rw [comp_aeval_apply,eq,evaluate_ratios]

end Scale

section Restriction

variable (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (a : Fin (n+1)) (f : T ⟶ Y) [IsClosedImmersion f]
    (M : Fin (n+1) → One k n)

private theorem scaled_zero [IsIntegral Y] [Nonempty (subschemeChart j a)]
    (along : ∀ G ∈ equations j, normalized (f ≫ j) a (variation M G) = 0) :
    letI := chartAlgebra (f ≫ j) a
    ∀ G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal, aeval (scaled (f ≫ j) a M) G = 0 := by
  letI := chartAlgebra (f ≫ j) a
  intro G mem
  rw [← sum_homogeneousComponent G,map_sum]
  apply Finset.sum_eq_zero
  intro d _
  let H : polyGrading k n d := ⟨homogeneousComponent d G, homogeneousComponent_mem d G⟩
  have van : H.val ∈ (j (genericPoint Y)).asHomogeneousIdeal :=
    homogeneousComponent_mem_of_mem (j (genericPoint Y)).asHomogeneousIdeal.isHomogeneous mem d
  have z₀ : normalized (f ≫ j) a H.val = 0 := by
    change (f.app (subschemeChart j a)).hom (normalized j a H.val) = 0
    rw [(normalized_zero_iff j a d H).mpr van,map_zero]
  have z₁ := along H.val (equation_mem j H (equation_of_generic j d H van))
  change aeval (scaled (f ≫ j) a M) H.val = 0
  rw [scaled_value,z₀,z₁]
  exact mul_zero _

/-- A linear motion gives a genuine infinitesimal point of the original
affine chart with values in the functions on the curve. -/
private theorem chart_motion [IsIntegral Y] [Nonempty (subschemeChart j a)]
    (along : ∀ G ∈ equations j, normalized (f ≫ j) a (variation M G) = 0) :
    letI := chartAlgebra (f ≫ j) a
    ∃ φ : chart j a →+* Inf (chart (f ≫ j) a),
      (∀ t, (φ t).fst = (f.app (subschemeChart j a)).hom t) ∧
      (∀ G, φ (normalized j a G) = aeval (scaled (f ≫ j) a M) G) ∧
      ∀ L : One k n, normalized (f ≫ j) a L.val = 0 →
        (φ (normalized j a L.val)).snd = normalized (f ≫ j) a (variation M L.val) := by
  letI := chartAlgebra (f ≫ j) a
  obtain ⟨φ,h⟩ := chart_evaluation j a _ (pivot (f ≫ j) a M) (scaled_zero j a f M along)
  refine ⟨φ,?_,h,?_⟩
  · intro t
    obtain ⟨G,rfl⟩ := normalized_surjective j a t
    rw [h,scaled_reduction] <;> rfl
  · intro L e
    rw [h,scaled_value,pow_one,inf_mul,e]
    change 1 * normalized (f ≫ j) a (variation M L.val) + 0 * _ = _
    rw [one_mul,zero_mul,add_zero]

set_option maxHeartbeats 500000 in
theorem lifted_chart [IsIntegral Y] [Nonempty (subschemeChart j a)]
    (x : Fin (n+1) → k) (σ : chart (f ≫ j) a →+* k) :
    letI := chartAlgebra j a
    ∀ (ρ : chart j a →ₐ[k] k) (α : chart j a →ₐ[k] Inf k),
    (∀ t, σ ((f.app (subschemeChart j a)).hom t) = ρ t) →
    (∀ i, ρ (coordRatio j a i) = x i) → (∀ t, (α t).fst = ρ t) →
    (∀ i, aeval x (M i).val = (α (coordRatio j a i)).snd) →
    (∀ G ∈ equations j, normalized (f ≫ j) a (variation M G) = 0) →
    ∃ φ : chart j a →+* Inf (chart (f ≫ j) a),
      (∀ t, (φ t).fst = (f.app (subschemeChart j a)).hom t) ∧
      (∀ t, σ (φ t).snd = (α t).snd) ∧
      ∀ L : One k n, normalized (f ≫ j) a L.val = 0 →
        (φ (normalized j a L.val)).snd = normalized (f ≫ j) a (variation M L.val) := by
  letI := chartAlgebra j a
  letI := chartAlgebra (f ≫ j) a
  intro ρ α square acts res motion along
  obtain ⟨φ,base,ev,linear⟩ := chart_motion j a f M along
  have specializes (G : MvPolynomial (Fin (n+1)) k) :
      σ (normalized (f ≫ j) a G) = aeval x G := by
    refine (square (normalized j a G)).trans ?_
    rw [← evaluate_ratios,comp_aeval_apply,show (fun i => ρ (coordRatio j a i)) = x from funext acts]
  have constants (c : k) :
      σ (algebraMap k (chart (f ≫ j) a) c) = algebraMap k k c :=
    (congrArg σ (normalized_C (f ≫ j) a c).symm).trans
      ((specializes (C c)).trans (aeval_C x c))
  let σ' : chart (f ≫ j) a →ₐ[k] k := { σ with commutes' := constants }
  let ψ := infMap σ'
  have scale_eq : ψ (scale (f ≫ j) a M) = 1 := by
    apply TrivSqZeroExt.ext
    · exact map_one σ
    · change σ (-normalized (f ≫ j) a (M a).val) = 0
      rw [map_neg,specializes,motion,normalized_self,map_one,TrivSqZeroExt.snd_one,neg_zero]
  have coord : (fun i => ψ (scaled (f ≫ j) a M i)) = (fun i => α (coordRatio j a i)) := by
    funext i
    rw [scaled,map_mul,scale_eq,one_mul]
    apply TrivSqZeroExt.ext
    · exact (square (coordRatio j a i)).trans (res _).symm
    · exact (specializes (M i).val).trans (motion i)
  refine ⟨φ,base,fun t => ?_,linear⟩
  obtain ⟨G,rfl⟩ := normalized_surjective j a t
  have eq : ψ (φ (normalized j a G)) = α (normalized j a G) := by
    rw [ev,comp_aeval_apply,coord]
    exact ((comp_aeval_apply (coordRatio j a) α G).symm.trans
      (congrArg α (evaluate_ratios j a G)))
  exact congrArg TrivSqZeroExt.snd eq

end Restriction
end
end FanoThreefolds.PanelE.GenusBound.Conic
