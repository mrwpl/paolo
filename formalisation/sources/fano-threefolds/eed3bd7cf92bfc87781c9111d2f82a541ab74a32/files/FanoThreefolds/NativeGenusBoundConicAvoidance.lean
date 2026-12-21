import FanoThreefolds.NativeGenusBoundConicDeterminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Exclude an incidence condition at infinity over a principal open of
the original marked chart. Changing the parameter while preserving the
initial mark then excludes the same condition at every other point. -/

open MvPolynomial

universe u
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine Conic
noncomputable section
variable {k A B R : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] {n : ℕ}

private def dual (a : Fin (n+1)) (x y z : Fin (n+1) → B)
    (w : Fin (n+1) × Fin (n+1) → B) : B :=
  (∑ p, w p * minor a p.1 p.2 x y z) - 1

private def incident (a : Fin (n+1)) (x y z : Fin (n+1) → B)
    (w : Fin (n+1) × Fin (n+1) → B)
    (S T : Set (MvPolynomial (Fin (n+1)) k)) : Ideal B :=
  Ideal.span (insert (dual a x y z w)
    (Set.range (fun p : S × ℕ => (aeval (binary x y z) p.1.val).coeff p.2) ∪
     Set.range (fun p : T => aeval z p.val)))

private theorem incident_iff (a : Fin (n+1)) (x y z : Fin (n+1) → B)
    (w : Fin (n+1) × Fin (n+1) → B)
    (S T : Set (MvPolynomial (Fin (n+1)) k)) (φ : B →ₐ[k] R) :
    (∀ b ∈ incident a x y z w S T, φ b = 0) ↔
      dual a (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i))
        (fun p => φ (w p)) = 0 ∧
      LiesOn S (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i)) ∧
      ∀ G ∈ T, aeval (fun i => φ (z i)) G = 0 := by
  have first : φ (dual a x y z w) =
      dual a (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i))
        (fun p => φ (w p)) := by
    simp only [dual,minor,map_sub,map_sum,map_mul,map_one]
  change incident a x y z w S T ≤ RingHom.ker φ ↔ _
  rw [incident,Ideal.span_le]
  constructor
  · intro sub
    refine ⟨first.symm.trans (RingHom.mem_ker.mp (sub (Set.mem_insert _ _))),?_,?_⟩
    · intro G hG
      rw [← map_binary φ x y z]
      apply Polynomial.ext
      intro d
      rw [Polynomial.coeff_mapAlgHom_apply,Polynomial.coeff_zero]
      exact RingHom.mem_ker.mp (sub (Set.mem_insert_of_mem _
        (Or.inl (Set.mem_range_self ((⟨G,hG⟩ : S),d)))))
    · intro G hG
      rw [← comp_aeval_apply z φ]
      exact RingHom.mem_ker.mp (sub (Set.mem_insert_of_mem _
        (Or.inr (Set.mem_range_self (⟨G,hG⟩ : T)))))
  · rintro ⟨hw,onS,onT⟩ b hb
    apply RingHom.mem_ker.mpr
    rcases Set.mem_insert_iff.mp hb with rfl|(⟨⟨G,d⟩,rfl⟩|⟨G,rfl⟩)
    · exact first.trans hw
    · change φ ((aeval (binary x y z) G.val).coeff d) = 0
      rw [← Polynomial.coeff_mapAlgHom_apply,map_binary,onS _ G.property,Polynomial.coeff_zero]
    · change φ (aeval z G.val) = 0
      rw [comp_aeval_apply,onT _ G.property]

set_option maxHeartbeats 550000 in
theorem endpoint_open [IsDomain A] (a : Fin (n+1)) (x : Fin (n+1) → A)
    (S T : Set (MvPolynomial (Fin (n+1)) k))
    (bad : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (ρ : A →ₐ[k] K),
      Function.Injective ρ → ∀ y z : Fin (n+1) → K,
        (∃ i l, minor a i l (fun t => ρ (x t)) y z ≠ 0) →
        LiesOn S (fun t => ρ (x t)) y z → (∀ G ∈ T, aeval z G = 0) → False) :
    ∃ h : A, h ≠ 0 ∧ ∀ ρ : A →ₐ[k] k, ρ h ≠ 0 → ∀ y z : Fin (n+1) → k,
      (∃ i l, minor a i l (fun t => ρ (x t)) y z ≠ 0) →
      LiesOn S (fun t => ρ (x t)) y z → ¬ ∀ G ∈ T, aeval z G = 0 := by
  classical
  let P := MvPolynomial (Fin (n+1) ⊕ Fin (n+1) ⊕ (Fin (n+1) × Fin (n+1))) A
  let e := IsScalarTower.toAlgHom k A P
  let X₀ (i : Fin (n+1)) := e (x i)
  let Y : Fin (n+1) → P := fun i => MvPolynomial.X (.inl i)
  let Z : Fin (n+1) → P := fun i => MvPolynomial.X (.inr (.inl i))
  let W : Fin (n+1) × Fin (n+1) → P := fun p => MvPolynomial.X (.inr (.inr p))
  let I := incident a X₀ Y Z W S T
  obtain ⟨h,nh,mem⟩ := eliminate_over_domain e I fun K _ _ φ kills inj => by
    let L := AlgebraicClosure K
    let ι := IsScalarTower.toAlgHom k K L
    let ψ := ι.comp φ
    have van (r) (hr : r ∈ I) : ψ r = 0 := (congrArg ι (kills r hr)).trans (map_zero _)
    obtain ⟨one,onS,onT⟩ := (incident_iff a X₀ Y Z W S T ψ).mp van
    refine bad L (ψ.comp e) ((algebraMap K L).injective.comp inj)
      (fun i => ψ (Y i)) (fun i => ψ (Z i)) ?_ onS onT
    change ∃ i l, minor a i l (fun i => ψ (X₀ i)) (fun i => ψ (Y i)) (fun i => ψ (Z i)) ≠ 0
    by_contra! zero
    simp [dual,zero] at one
  refine ⟨h,nh,?_⟩
  rintro ρ live y z ⟨i,l,nz⟩ onS onT
  let w := fun p : Fin (n+1) × Fin (n+1) =>
    if p = (i,l) then (minor a i l (fun t => ρ (x t)) y z)⁻¹ else 0
  have hw : dual a (fun t => ρ (x t)) y z w = 0 := by simp [dual,w,ite_mul,nz]
  letI : Algebra A k := ρ.toAlgebra
  letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq fun r => (ρ.commutes r).symm
  let vals := Sum.elim y (Sum.elim z w)
  let φ := (aeval vals : P →ₐ[A] k).restrictScalars k
  have scale (r : A) : φ (e r) = ρ r := aeval_C vals r
  have hx : (fun i => φ (X₀ i)) = (fun i => ρ (x i)) := funext fun i => scale _
  have hy : (fun i => φ (Y i)) = y := funext fun i => aeval_X (R := A) vals (.inl i)
  have hz : (fun i => φ (Z i)) = z :=
    funext fun i => aeval_X (R := A) vals (.inr (.inl i))
  have hw' : (fun p => φ (W p)) = w :=
    funext fun p => aeval_X (R := A) vals (.inr (.inr p))
  apply live
  rw [← scale h]
  refine (incident_iff a X₀ Y Z W S T φ).mpr ?_ _ mem
  rw [hx,hy,hz,hw']
  exact ⟨hw,onS,onT⟩

variable {a : Fin (n+1)} {x y z : Fin (n+1) → k}

/-- The value at a finite point, in the chosen representative of the map. -/
def atPoint (x y z : Fin (n+1) → k) (t : k) (i : Fin (n+1)) : k :=
  x i + t * y i + t^2 * z i

theorem atPoint_eq (x y z : Fin (n+1) → k) (t : k) (i : Fin (n+1)) :
    Polynomial.aeval t (binary x y z i) = atPoint x y z t i := by
  simp only [atPoint,binary,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X] <;> rfl

theorem move_to_infinity (S : Set (MvPolynomial (Fin (n+1)) k))
    (hom : ∀ G ∈ S, ∃ d, G.IsHomogeneous d) (xa : x a = 1)
    (rank : ∃ i l, minor a i l x y z ≠ 0) (onS : LiesOn S x y z)
    (t : k) (nt : t ≠ 0) :
    ∃ v : Fin (n+1) → k, (∃ i l, minor a i l x v (atPoint x y z t) ≠ 0) ∧
      LiesOn S x v (atPoint x y z t) := by
  let v := fun i => 2 * x i + t * y i
  obtain ⟨i,l,nz⟩ := rank
  refine ⟨v,⟨i,l,?_⟩,?_⟩
  · have det : minor a i l x v (atPoint x y z t) = t^3 * minor a i l x y z := by
      simp only [minor,v,atPoint,xa]
      ring
    exact det.symm ▸ mul_ne_zero (pow_ne_zero _ nt) nz
  · intro G m
    obtain ⟨d,hd⟩ := hom G m
    let T := parameter k
    let f := algebraMap k (lineField k)
    have tr : Transcendental k T := transcendental_fraction k
    have live : 1 + T ≠ 0 := by
      intro eq
      have e : T = f (-1) := by rw [map_neg,map_one]; linear_combination eq
      apply tr
      rw [e]
      exact isAlgebraic_algebraMap (-1 : k)
    let r := T * f t / (1 + T)
    let ev := (Polynomial.aeval T : Polynomial k →ₐ[k] lineField k)
    have scale : (fun i => ev (binary x v (atPoint x y z t) i)) =
        (fun i => (1 + T)^2 * Polynomial.aeval r (binary x y z i)) := by
      funext b
      simp only [ev,binary,v,atPoint,map_add,map_mul,map_pow,Polynomial.aeval_C,
        Polynomial.aeval_X,map_ofNat]
      unfold r f
      field_simp
      <;> ring
    have old := comp_aeval_apply (binary x y z) (Polynomial.aeval r) G
    rw [onS _ m,map_zero] at old
    apply (transcendental_iff_injective.mp tr)
    rw [map_zero,comp_aeval_apply,scale]
    exact (Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      f (fun i => Polynomial.aeval r (binary x y z i)) ((1 + T)^2) hd).trans
        ((congrArg (((1 + T)^2)^d * ·) old.symm).trans (mul_zero _))

end
end FanoThreefolds.PanelE.GenusBound.GenericConic
