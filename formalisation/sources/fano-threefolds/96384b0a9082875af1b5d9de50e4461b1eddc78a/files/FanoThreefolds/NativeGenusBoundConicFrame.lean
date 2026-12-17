import FanoThreefolds.NativeGenusBoundPlanePolar

/-! Choose a tangent and a transverse vector in the plane of an
integral marked conic, and recover a transcendental pencil parameter. -/

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Projection

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsDomain R]
  {n : ℕ}

/-- The quadric on the affine plane has the form
`D s + Q r² + B r s + C s²` with `D Q ≠ 0`. -/
structure Adapted (a i j : Fin (n+1)) (x b c : Fin (n+1) → k)
    (δ : Fin (n+1) → R) (r s : R) (F : polyGrading k n 2) : Prop where
  atMark : b a = 0 ∧ c a = 0
  first : b i = 1 ∧ c i = 0
  second : c j = 1
  tangent : directional x b F.val = 0
  transverse : directional x c F.val ≠ 0
  tangentSquare : aeval b F.val ≠ 0
  firstNe : r ≠ 0
  notScalar : ∀ t : k, t • r ≠ s
  coordinates : ∀ l, r * algebraMap k R (b l) + s * algebraMap k R (c l) = δ l
  relation : s * algebraMap k R (directional x c F.val) +
    (r^2 * algebraMap k R (aeval b F.val) +
    r*s * algebraMap k R (directional b c F.val) +
    s^2 * algebraMap k R (aeval c F.val)) = 0

private theorem swap_free {r s : R} (hr : r ≠ 0) (ind : ∀ t : k, t • r ≠ s) :
    s ≠ 0 ∧ ∀ t : k, t • s ≠ r := by
  refine ⟨fun e => ind 0 ((zero_smul k r).trans e.symm),?_⟩
  intro t eq
  have nt : t ≠ 0 := by
    intro e
    rw [e,zero_smul] at eq
    exact hr eq.symm
  apply ind t⁻¹
  rw [← eq,inv_smul_smul₀ nt]

private theorem adjust (a i j : Fin (n+1)) (x u v : Fin (n+1) → k)
    (δ : Fin (n+1) → R) (ρ : R →ₐ[k] k) (mark : ∀ l, ρ (δ l) = 0)
    (piv : Pivots a i j u v)
    (ni : δ i ≠ 0) (ind : ∀ t : k, t • δ i ≠ δ j)
    (decomp : ∀ l, u l • δ i + v l • δ j = δ l)
    (F : polyGrading k n 2) (atx : aeval x F.val = 0)
    (along : aeval (fun l => algebraMap k R (x l) + δ l) F.val = 0)
    (transverse : directional x v F.val ≠ 0) :
    ∃ b s, Adapted a i j x b v δ (δ i) s F := by
  let t := directional x u F.val / directional x v F.val
  let b (l) := u l - t * v l
  let s := δ j + algebraMap k R t * δ i
  have miss (z : k) : z • δ i ≠ s := by
    intro eq
    apply ind (z-t)
    rw [sub_smul,eq,Algebra.smul_def]
    exact add_sub_cancel_right _ _
  have ns : s ≠ 0 := fun e => miss 0 ((zero_smul k _).trans e.symm)
  have ms : ρ s = 0 := by simp only [s,map_add,map_mul,mark,mul_zero,add_zero]
  have coord (l) : δ i * algebraMap k R (b l) + s * algebraMap k R (v l) = δ l := by
    refine Eq.trans ?_ (decomp l)
    simp only [b,s,map_sub,map_mul,Algebra.smul_def]
    ring
  have tan : directional x b F.val = 0 := by
    have eq : directional x b F.val = directional x u F.val - t * directional x v F.val := by
      simp only [directional,b,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [eq,show t * directional x v F.val = directional x u F.val from
      div_mul_cancel₀ _ transverse,sub_self]
  have plane : aeval (fun l => algebraMap k R (x l) +
      (δ i * algebraMap k R (b l) + s * algebraMap k R (v l))) F.val = 0 := by
    simp only [coord]
    exact along
  have square := tangent_square x b v (δ i) s ρ (mark i) ms ns F atx tan transverse plane
  have rel := plane_relation x b v (δ i) s F atx plane
  rw [tan,map_zero,mul_zero,zero_add] at rel
  refine ⟨b,s,⟨⟨?_,piv.atMark.2⟩,⟨?_,piv.first.2⟩,piv.second.2,
    tan,transverse,square,ni,miss,coord,rel⟩⟩
  · simp only [b,piv.atMark.1,piv.atMark.2,mul_zero,sub_zero]
  · simp only [b,piv.first.1,piv.first.2,mul_zero,sub_zero]

theorem frame (a i j : Fin (n+1)) (x u v : Fin (n+1) → k)
    (δ : Fin (n+1) → R) (ρ : R →ₐ[k] k) (mark : ∀ l, ρ (δ l) = 0)
    (piv : Pivots a i j u v) (ind : LinearIndependent k ![δ i,δ j])
    (decomp : ∀ l, u l • δ i + v l • δ j = δ l)
    (F : polyGrading k n 2) (atx : aeval x F.val = 0)
    (along : aeval (fun l => algebraMap k R (x l) + δ l) F.val = 0)
    (polar : aeval δ (polarForm x F).val ≠ 0) :
    ∃ i j b c r s, Adapted a i j x b c δ r s F := by
  have independent : δ j ≠ 0 ∧ ∀ t : k, t • δ j ≠ δ i := linearIndependent_fin2.mp ind
  rcases plane_orientation x u v δ (δ i) (δ j) decomp F polar with left|right
  · have swapped : Pivots a j i v u :=
      ⟨piv.atMark.symm,piv.second.symm,piv.first.symm⟩
    obtain ⟨b,s,good⟩ := adjust a j i x v u δ ρ mark swapped independent.1 independent.2
      (fun l => (add_comm _ _).trans (decomp l)) F atx along left
    exact ⟨j,i,b,u,δ j,s,good⟩
  · obtain ⟨ni,no⟩ := swap_free independent.1 independent.2
    obtain ⟨b,s,good⟩ := adjust a i j x u v δ ρ mark piv ni no decomp F atx along right
    exact ⟨i,j,b,v,δ i,s,good⟩

theorem transcendental_slope [IsAlgClosed k] (r s : R)
    (nr : r ≠ 0) (ind : ∀ t : k, t • r ≠ s) :
    Transcendental k (algebraMap R (FractionRing R) s / algebraMap R (FractionRing R) r) := by
  let K := FractionRing R
  let t := algebraMap R K s / algebraMap R K r
  intro alg
  let z : integralClosure k K := ⟨t,alg.isIntegral⟩
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := integralClosure k K)).surjective z
  have eq : algebraMap k K a = t := congrArg (fun b : integralClosure k K => (b : K)) ha
  apply ind a
  apply IsFractionRing.injective R K
  rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply k R K,eq]
  exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr nr)

end FanoThreefolds.PanelE.GenusBound.Conic
