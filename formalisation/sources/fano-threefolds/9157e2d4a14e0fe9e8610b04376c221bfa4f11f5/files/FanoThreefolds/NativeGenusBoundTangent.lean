import FanoThreefolds.NativeGenusBoundQuadricComponent
import FanoThreefolds.NativeGenusBoundPolarLine
import StacksFrontier.AlgebraicGeometry.SegreEmbedding.PolyChart

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.LowGenus

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Projection

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {N n : ℕ} {Y : Scheme.{u}}
    {K : Type v} [Field K] [Algebra k K]

/-- Every homogeneous equation vanishing on the source vanishes on
the entire parametrized line through the two supplied points.
It suffices to test tangency on the quadratic equations. -/
theorem tangent_open [IsAlgClosed k] [CharZero k] (s : Y ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] [IsIntegral Y]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) :
    ∃ U : Y.Opens, genericPoint Y ∈ U ∧ ∀ y ∈ U, ∀ z : Y,
      ∀ (L : Type v) [Field L] [Algebra k L] (a b : Fin (n+7) → L),
      presents k (j y) a → presents k (j z) b →
      (∀ F : polyGrading k (n+6) 2, PanelG.RegularCut.equationIdeal F ≤ j.ker →
        directional a b F.val = 0) →
      ∀ G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal, aeval (lineVariables a b) G = 0 := by
  obtain ⟨F,_,each,U,gen,only⟩ := quadratic_component s dim v j comp
  refine ⟨U,gen,?_⟩
  intro y hy z L _ _ a b ha hb tangent
  refine line_on_component a b _ (j y) ha F (only y hy) ?_ ?_ ?_
  · exact fun i => mem_imagePrime_of_equation j 2 (F i) (each i) y
  · exact fun i => (hb 2 (F i)).mpr (mem_imagePrime_of_equation j 2 (F i) (each i) z)
  · exact fun i => tangent (F i) (each i)

/-- The set-theoretic consequence at every point of that line,
including points outside the separating open. -/
theorem line_in_image [IsIntegral Y] (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N))
    [IsClosedImmersion j] (a b : Fin (N+1) → K)
    (line : ∀ G ∈ (j (genericPoint Y)).asHomogeneousIdeal.toIdeal, aeval (lineVariables a b) G = 0)
    (x : AlgebraicGeometry.Proj (polyGrading k N)) (z t : K)
    (rep : presents k x (fun i => z * a i + t * b i)) :
    x ∈ Set.range j := by
  apply in_image_of_prime_le j x
  intro G hG
  rw [← MvPolynomial.sum_homogeneousComponent G]
  apply Ideal.sum_mem
  intro d _
  let F : polyGrading k N d := ⟨homogeneousComponent d G,homogeneousComponent_mem d G⟩
  have mem := homogeneousComponent_mem_of_mem
    (j (genericPoint Y)).asHomogeneousIdeal.isHomogeneous hG d
  apply (rep d F).mp
  simpa only [Algebra.algebraMap_self_apply] using specialize_line a b z t F.val (line F.val mem)

theorem generic_coordinate_ne_zero [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (comp : CompletePolarization s j)
    (a : Fin (N+1) → K) (rep : presents k (j (genericPoint Y)) a) (i : Fin (N+1)) : a i ≠ 0 := by
  intro zero
  let F : polyGrading k N 1 := ⟨X i,isHomogeneous_X k i⟩
  have mem := (rep 1 F).mp ((aeval_X a i).trans zero)
  exact X_ne_zero i (congrArg Subtype.val (linear_zero_of_mem_genericPrime j comp.2.2.1 F mem))

theorem presents_rescale (x : AlgebraicGeometry.Proj (polyGrading k N)) (a : Fin (N+1) → K)
    (rep : presents k x a) (r : K) (hr : r ≠ 0) :
    presents k x (fun i => r * a i) := by
  intro d F
  have eq : aeval (fun i => r * a i) F.val = r^d * aeval a F.val :=
    Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      (algebraMap k K) a r F.property
  rw [eq,mul_eq_zero,or_iff_right (pow_ne_zero d hr),rep d F]

/-- Normalize two independent homogeneous coordinates on the line.
The resulting two affine chart maps have parameters X and X⁻¹. -/
theorem line_frame (x : AlgebraicGeometry.Proj (polyGrading k N)) (a b : Fin (N+1) → K)
    (rep : presents k x a) (i j : Fin (N+1)) (ai : a i ≠ 0)
    (ind : a i * b j - a j * b i ≠ 0)
    (line : ∀ G ∈ x.asHomogeneousIdeal.toIdeal, aeval (lineVariables a b) G = 0) :
    ∃ c d : Fin (N+1) → K, c i = 1 ∧ c j = 0 ∧ d i = 0 ∧ d j = 1 ∧
      presents k x (fun r => c r + (a j / a i) * d r) ∧
      ∀ G ∈ x.asHomogeneousIdeal.toIdeal, aeval (lineVariables c d) G = 0 := by
  let Δ := a i * b j - a j * b i
  let u := b j / Δ
  let v := -(a j) / Δ
  let w := -(b i) / Δ
  let e := a i / Δ
  let c (r : Fin (N+1)) := u * a r + v * b r
  let d (r : Fin (N+1)) := w * a r + e * b r
  have nz : Δ ≠ 0 := ind
  refine ⟨c,d,?_,?_,?_,?_,?_,?_⟩
  · unfold c u v
    field_simp [nz] <;> (try unfold Δ) <;> ring
  · unfold c u v
    ring
  · unfold d w e
    ring
  · unfold d w e
    field_simp [nz] <;> (try unfold Δ) <;> ring
  · have eq : (fun r => c r + (a j / a i) * d r) = (fun r => (a i)⁻¹ * a r) := by
      funext r
      unfold c d u v w e
      field_simp [nz,ai] <;> (try unfold Δ) <;> ring
    rw [eq]
    exact presents_rescale x a rep _ (inv_ne_zero ai)
  · intro G hG
    let z : MvPolynomial (Fin 2) K := X 0 * C u + X 1 * C w
    let t : MvPolynomial (Fin 2) K := X 0 * C v + X 1 * C e
    have eq : lineVariables c d =
        (fun r => z * algebraMap K (MvPolynomial (Fin 2) K) (a r) +
          t * algebraMap K (MvPolynomial (Fin 2) K) (b r)) := by
      funext r
      simp only [lineVariables,c,d,z,t,MvPolynomial.algebraMap_eq,map_add,map_mul]
      ring
    rw [eq]
    exact specialize_line a b z t G (line G hG)

end FanoThreefolds.PanelE.GenusBound.Projection
