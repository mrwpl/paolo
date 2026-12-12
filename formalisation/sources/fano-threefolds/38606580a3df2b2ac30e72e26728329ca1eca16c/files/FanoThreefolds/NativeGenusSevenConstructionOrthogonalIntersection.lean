import FanoThreefolds.NativeGenusSevenConstructionPivotParity

open Matrix Submodule
open scoped Matrix
namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal
variable {K : Type*} [Field K]

/-- The fixed isotropic five-plane spanned by the second vectors of the five
original hyperbolic pairs. -/
def secondCoordinatePlane (K : Type*) [Field K] : Submodule K (Fin 10 → K) where
  carrier := {u | ∀ j, u (e j) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro v w hv hw j
    change v (e j) + w (e j) = 0
    rw [hv,hw,zero_add]
  smul_mem' := by
    intro c v hv j
    change c * v (e j) = 0
    rw [hv,mul_zero]

/-- The common subspace of the row span and the fixed second coordinate plane. -/
abbrev rowIntersectionWithSecondPlane (M : Matrix (Fin 5) (Fin 10) K) :
    Submodule K (Fin 10 → K) :=
  LinearMap.range M.vecMulLinear ⊓ secondCoordinatePlane K

/-- The actual intersection of the row space and the fixed isotropic plane.
The normalized pivot witnesses the row map is an isomorphism onto its range. -/
theorem oppositeNullity_eq_intersection_finrank (M : Matrix (Fin 5) (Fin 10) K)
    (c : Fin 5 → Fin 10) (piv : ∀ i j, M i (c j) = if i=j then 1 else 0) :
    oppositeNullity M = Module.finrank K ↥(rowIntersectionWithSecondPlane M) := by
  let A := M.submatrix id e
  let T := LinearMap.ker A.vecMulLinear
  let P := rowIntersectionWithSecondPlane M
  let row : T →ₗ[K] P := (M.vecMulLinear.domRestrict T).codRestrict P (fun w => by
    refine ⟨⟨w.val,rfl⟩,?_⟩
    intro j
    exact congrFun (show w.val ᵥ* A = 0 from w.property) j)
  have bij : Function.Bijective row := by
    constructor
    · intro v w h
      apply Subtype.ext
      funext i
      have atPivot (a : Fin 5 → K) : (a ᵥ* M) (c i) = a i := by
        simp [Matrix.vecMul,dotProduct,piv]
      exact (atPivot v.val).symm.trans ((congrFun (congrArg Subtype.val h) (c i)).trans (atPivot w.val))
    · intro x
      obtain ⟨w,hw⟩ := x.property.1
      have wt : w ∈ T := by
        change w ᵥ* A = 0
        funext j
        exact (congrFun hw (e j)).trans (x.property.2 j)
      exact ⟨⟨w,wt⟩,Subtype.ext hw⟩
  have eqd : Module.finrank K T = Module.finrank K P := (LinearEquiv.ofBijective row bij).finrank_eq
  have formula := A.vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear A, ←Matrix.rank_eq_finrank_span_row A] at formula
  have five : Module.finrank K (Fin 5 → K) = 5 := by simp
  rw [five] at formula
  change 5 - A.rank = Module.finrank K P
  rw [←eqd]
  change 5 - A.rank = Module.finrank K (LinearMap.ker A.vecMulLinear)
  omega

/-- The standard parity criterion for the positive split maximal orthogonal
Grassmannian component, using the actual intersection of two five-planes. -/
theorem even_pivot_iff_even_intersection [CharZero K] (M : Matrix (Fin 5) (Fin 10) K)
    (c : Fin 5 → Fin 10) (piv : ∀ i j, M i (c j) = if i=j then 1 else 0)
    (iso : TotallyIsotropic M) :
    (∃ j : Fin 16, IsUnit (M.submatrix id (chosen (evenMask j))).det) ↔
      Even (Module.finrank K ↥(rowIntersectionWithSecondPlane M)) :=
  (exists_even_pivot_iff M c piv iso).trans
    (iff_of_eq (congrArg Even (oppositeNullity_eq_intersection_finrank M c piv)))

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
