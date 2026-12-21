import FanoThreefolds.NativeGenusNineRecognitionCofactorQuadrics
import FanoThreefolds.NativeGenusNineRecognitionPlaneTest

open MvPolynomial
open FanoThreefolds.PanelB.LinearSection

universe u v w
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusBound.Products

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

private def corner (b c : k) (x : Vec V) :=
  (b*b) • x 0 + (2*b*c) • x 1 + (c*c) • x 2

private def left (b c : k) (x : Vec V) := - (b • x 0 + c • x 1)
private def right (b c : k) (x : Vec V) := - (b • x 1 + c • x 2)

/-- The plane of symmetric matrices killing a prescribed normalized vector. -/
private def kernelPlane (i : Fin 3) (v : Vec k) (x : Vec V) : Six V :=
  ![![corner (v 1) (v 2) x,left (v 1) (v 2) x,right (v 1) (v 2) x,x 0,x 1,x 2],
    ![x 0,left (v 0) (v 2) x,x 1,corner (v 0) (v 2) x,right (v 0) (v 2) x,x 2],
    ![x 0,x 1,left (v 0) (v 1) x,x 2,right (v 0) (v 1) x,corner (v 0) (v 1) x]] i

private theorem kernelPlane_span (i : Fin 3) (v : Vec k) (x : Vec V) (j : Fin 3) :
    ∃ t : Fin 6, kernelPlane i v x t = x j := by
  fin_cases i <;> fin_cases j
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨3,rfl⟩

variable {D : Type w} [CommRing D] [Algebra k D]

set_option maxHeartbeats 740000 in
private theorem kernelPlane_cof (i : Fin 3) (v : Vec k) (hv : v i = 1) (x : Vec V)
    (l : V →ₗ[k] D) (j : Fin 6) :
    cof (fun t => l (kernelPlane i v x t)) j =
      (l (x 0)*l (x 2) - l (x 1)*l (x 1)) * algebraMap k D (sq v j) := by
  have h2 : algebraMap k D 2 = 2 := by
    rw [← one_add_one_eq_two (R := k),map_add,map_one,one_add_one_eq_two]
  fin_cases i
  · change v 0 = 1 at hv
    fin_cases j <;> simp [cof,kernelPlane,corner,left,right,sq,hv,h2,Algebra.smul_def] <;> ring
  · change v 1 = 1 at hv
    fin_cases j <;> simp [cof,kernelPlane,corner,left,right,sq,hv,h2,Algebra.smul_def] <;> ring
  · change v 2 = 1 at hv
    fin_cases j <;> simp [cof,kernelPlane,corner,left,right,sq,hv,h2,Algebra.smul_def] <;> ring

theorem Frame.no_square {r : Seven k →ₗ[k] PlaneForms k 2} (f : Frame r)
    (a : Vec (Six k)) (p : Vec (Seven k))
    (avoid : Slice.AvoidsPlanes (fun i => f.relation (a i,p i)))
    (i : Fin 3) (v : Vec k) (hv : v i = 1)
    (rows : ∀ t, ∑ j, a t j * sq v j = 0) : False := by
  let x : Vec (One k 2) := variableBasis k 2
  let y := kernelPlane i v x
  obtain ⟨R,hR,hz⟩ := f.assign y 0
  have onto : Function.Surjective R := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (variableBasis k 2).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨t,ht⟩ := kernelPlane_span i v x j
    exact ⟨f.y t,(hR t).trans ht⟩
  obtain ⟨b,hb,eq⟩ := realized_substitution R onto
  let l := (One k 2).subtype
  let φ : MvPolynomial (Fin 7) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (fun t => (b t).val)
  have eval (w : Seven k) : φ w.val = l (R w) := by
    rw [← eq]
    rfl
  apply avoid b hb
  intro t
  change φ (f.relation (a t,p t)).val = 0
  rw [f.evaluate,eval,hz,map_zero,zero_mul,add_zero]
  have block : (fun j => φ (f.Y j)) = fun j => l (kernelPlane i v x j) :=
    funext fun j => (eval (f.y j)).trans (congrArg l (hR j))
  rw [block]
  let δ := l (x 0) * l (x 2) - l (x 1)*l (x 1)
  have eq' (j : Fin 6) :
      a t j • cof (fun j => l (kernelPlane i v x j)) j =
        δ * algebraMap k (MvPolynomial (Fin 3) k) (a t j * sq v j) := by
    rw [kernelPlane_cof i v hv x l j,Algebra.smul_def,map_mul]
    exact mul_left_comm _ _ _
  simp only [eq',← Finset.mul_sum,← map_sum,rows,map_zero,mul_zero]

theorem sq_smul (c : k) (v : Vec k) : sq (c • v) = c^2 • sq v := by
  funext i
  fin_cases i <;> simp [sq] <;> ring

theorem Frame.no_rank_one {r : Seven k →ₗ[k] PlaneForms k 2} (f : Frame r)
    (a : Vec (Six k)) (p : Vec (Seven k))
    (avoid : Slice.AvoidsPlanes (fun i => f.relation (a i,p i)))
    (x : Six k) (rows : ∀ t, ∑ j, a t j * x j = 0) (ne : x ≠ 0) : cof x ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := diagonal_ne_zero x h ne
  let c := (mat x i i)⁻¹
  apply f.no_square a p avoid i (c • mat x i) (inv_mul_cancel₀ hi)
  intro t
  rw [sq_smul,← square_row x h i]
  have each (j : Fin 6) : a t j * (c^2 • mat x i i • x) j =
      (c^2 * mat x i i) * (a t j * x j) := by
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  simp only [each,← Finset.mul_sum,rows,mul_zero]

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
