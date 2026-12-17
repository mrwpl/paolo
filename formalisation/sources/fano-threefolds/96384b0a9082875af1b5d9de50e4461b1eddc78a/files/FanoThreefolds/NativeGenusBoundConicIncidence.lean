import FanoThreefolds.NativeGenusBoundConicParameter
import FanoThreefolds.NativeGenusBoundIncidence

/-! An affine incidence family for marked quadratic maps. All ambient
homogeneous equations may be imposed simultaneously. -/

open MvPolynomial

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic

variable {k A B R : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] {n : ℕ}

def LiesOn (S : Set (MvPolynomial (Fin (n+1)) k)) (x y z : Fin (n+1) → R) : Prop :=
  ∀ G ∈ S, aeval (binary x y z) G = 0

/-- Every infinitesimal motion of the marked point in the original
chart lifts to the two remaining columns of the parametrization. -/
def Moves (S : Set (MvPolynomial (Fin (n+1)) k)) (x : Fin (n+1) → A)
    (ρ : A →ₐ[k] k) (y z : Fin (n+1) → k) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra k C] (π : C →ₐ[k] k),
    IsNilpotent (RingHom.ker π) → ∀ α : A →ₐ[k] C, (∀ a, π (α a) = ρ a) →
    ∃ Y Z : Fin (n+1) → C, (∀ i, π (Y i) = y i) ∧ (∀ i, π (Z i) = z i) ∧
      LiesOn S (fun i => α (x i)) Y Z

theorem map_binary (φ : B →ₐ[k] R) (x y z : Fin (n+1) → B)
    (G : MvPolynomial (Fin (n+1)) k) :
    Polynomial.mapAlgHom φ (aeval (binary x y z) G) =
      aeval (binary (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i))) G := by
  rw [comp_aeval_apply]
  have eq : (fun i => Polynomial.mapAlgHom φ (binary x y z i)) =
      binary (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i)) := by
    funext i
    simp only [Polynomial.coe_mapAlgHom,binary,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X] <;> rfl
  rw [eq]

private def witness (a : Fin (n+1)) (x y z : Fin (n+1) → B)
    (w : Fin (n+1) × Fin (n+1) → B) : B :=
  (∑ p, w p * minor a p.1 p.2 x y z) - 1

private noncomputable def incidenceIdeal (S : Set (MvPolynomial (Fin (n+1)) k))
    (a : Fin (n+1)) (x y z : Fin (n+1) → B) (w : Fin (n+1) × Fin (n+1) → B) :
    Ideal B :=
  Ideal.span (insert (witness a x y z w) (Set.range (fun p : S × ℕ =>
    (aeval (binary x y z) p.1.val).coeff p.2)))

private theorem satisfies (S : Set (MvPolynomial (Fin (n+1)) k))
    (a : Fin (n+1)) (x y z : Fin (n+1) → B) (w : Fin (n+1) × Fin (n+1) → B)
    (φ : B →ₐ[k] R) :
    (∀ b ∈ incidenceIdeal S a x y z w, φ b = 0) ↔
      witness a (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i))
        (fun p => φ (w p)) = 0 ∧
      LiesOn S (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i)) := by
  have first : φ (witness a x y z w) =
      witness a (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i))
        (fun p => φ (w p)) := by
    simp only [witness,minor,map_sub,map_sum,map_mul,map_one]
  change incidenceIdeal S a x y z w ≤ RingHom.ker φ ↔ _
  rw [incidenceIdeal,Ideal.span_le]
  constructor
  · intro sub
    refine ⟨first.symm.trans (RingHom.mem_ker.mp (sub (Set.mem_insert _ _))),?_⟩
    intro G hG
    rw [← map_binary φ x y z]
    apply Polynomial.ext
    intro d
    rw [Polynomial.coeff_mapAlgHom_apply,Polynomial.coeff_zero]
    exact RingHom.mem_ker.mp (sub (Set.mem_insert_of_mem _
      (Set.mem_range_self ((⟨G,hG⟩ : S),d))))
  · rintro ⟨hw,onS⟩ b hb
    apply RingHom.mem_ker.mpr
    rcases Set.mem_insert_iff.mp hb with rfl|⟨⟨G,d⟩,rfl⟩
    · exact first.trans hw
    · change φ ((aeval (binary x y z) G.val).coeff d) = 0
      rw [← Polynomial.coeff_mapAlgHom_apply,map_binary,onS _ G.property,Polynomial.coeff_zero]

private theorem has_witness (a : Fin (n+1)) (x y z : Fin (n+1) → k) :
    (∃ i j, minor a i j x y z ≠ 0) ↔
      ∃ w : Fin (n+1) × Fin (n+1) → k, witness a x y z w = 0 := by
  classical
  constructor
  · rintro ⟨i,j,nz⟩
    refine ⟨fun p => if p = (i,j) then (minor a i j x y z)⁻¹ else 0,?_⟩
    simp [witness,ite_mul,nz]
  · rintro ⟨w,h⟩
    by_contra! bad
    simp [witness,bad] at h

set_option maxHeartbeats 650000 in
/-- A rank-three marked quadratic parametrization lying on all the prescribed
equations, with lifts of every infinitesimal motion in the chart. -/
theorem moving_parametrization [IsAlgClosed k] [CharZero k] [IsDomain A]
    [Algebra.FiniteType k A] (a : Fin (n+1)) (x : Fin (n+1) → A)
    (S : Set (MvPolynomial (Fin (n+1)) k)) (h : A) (nh : h ≠ 0)
    (hits : ∀ ρ : A →ₐ[k] k, ρ h ≠ 0 →
      ∃ y z : Fin (n+1) → k, (∃ i j, minor a i j (fun t => ρ (x t)) y z ≠ 0) ∧
        LiesOn S (fun t => ρ (x t)) y z) :
    ∃ (ρ : A →ₐ[k] k) (y z : Fin (n+1) → k), ρ h ≠ 0 ∧
      (∃ i j, minor a i j (fun t => ρ (x t)) y z ≠ 0) ∧
      LiesOn S (fun t => ρ (x t)) y z ∧ Moves S x ρ y z := by
  classical
  let P := MvPolynomial (Fin (n+1) ⊕ Fin (n+1) ⊕ (Fin (n+1) × Fin (n+1))) A
  let e := IsScalarTower.toAlgHom k A P
  let X₀ (i : Fin (n+1)) := e (x i)
  let Y : Fin (n+1) → P := fun i => MvPolynomial.X (.inl i)
  let Z : Fin (n+1) → P := fun i => MvPolynomial.X (.inr (.inl i))
  let W : Fin (n+1) × Fin (n+1) → P := fun p => MvPolynomial.X (.inr (.inr p))
  let I := incidenceIdeal S a X₀ Y Z W
  have all (ρ : A →ₐ[k] k) (hr : ρ h ≠ 0) : ∃ φ : P →ₐ[k] k,
      (∀ r, φ (algebraMap A P r) = ρ r) ∧ ∀ b ∈ I, φ b = 0 := by
    obtain ⟨y,z,nz,onS⟩ := hits ρ hr
    obtain ⟨w,hw⟩ := (has_witness a _ y z).mp nz
    letI : Algebra A k := ρ.toAlgebra
    letI : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq fun r => (ρ.commutes r).symm
    let vals := Sum.elim y (Sum.elim z w)
    let φ := (aeval vals : P →ₐ[A] k).restrictScalars k
    have scale (r : A) : φ (algebraMap A P r) = ρ r := aeval_C vals r
    have hx : (fun i => φ (X₀ i)) = (fun i => ρ (x i)) := funext fun i => scale _
    have hy : (fun i => φ (Y i)) = y := funext fun i => aeval_X (R := A) vals (.inl i)
    have hz : (fun i => φ (Z i)) = z :=
      funext fun i => aeval_X (R := A) vals (.inr (.inl i))
    have hw' : (fun p => φ (W p)) = w :=
      funext fun p => aeval_X (R := A) vals (.inr (.inr p))
    refine ⟨φ,scale,(satisfies S a X₀ Y Z W φ).mpr ?_⟩
    rw [hx,hy,hz,hw']
    exact ⟨hw,onS⟩
  obtain ⟨ψ,openAt,van,lifts⟩ := Incidence.exists_liftable k A I h nh all
  obtain ⟨hw,onS⟩ := (satisfies S a X₀ Y Z W ψ).mp van
  refine ⟨ψ.comp e,fun i => ψ (Y i),fun i => ψ (Z i),openAt,
    (has_witness a _ _ _).mpr ⟨fun p => ψ (W p),hw⟩,onS,?_⟩
  intro C _ _ π nil α tri
  obtain ⟨ν,red,coeff,eqs⟩ := lifts C π nil α tri
  have yes := ((satisfies S a X₀ Y Z W ν).mp eqs).2
  have eq : (fun i => ν (X₀ i)) = (fun i => α (x i)) := funext fun i => coeff _
  rw [eq] at yes
  exact ⟨fun i => ν (Y i),fun i => ν (Z i),fun i => red _,fun i => red _,yes⟩

end FanoThreefolds.PanelE.GenusBound.Conic
