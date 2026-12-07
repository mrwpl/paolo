/- UNCOMPILED supplementary candidate. Generic native genus-one degree-one weighted monomial basis and leading relation; copied from sibling.
Original source: projects/del-pezzo/lean/DelPezzo/CastelnuovoDegreeOneRing.lean
Original SHA-256: 17d9df8580e3db322f12ce36b22a939df632f178909c6c4438826c2aeee50b6e
Only imports/namespaces adapted; mathematical proof body unchanged. -/
import StacksFrontier.RingTheory.GradedAlgebra.GenusOneSectionRing

open Stacks.GenusOneSectionRing

namespace FanoThreefolds.DegreeOnePreparation.GenusOneDegreeOne

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] [Nontrivial A]

private theorem monomial_mem (D : Data 𝒜 1) {x y : A} (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3)
    (i j l : ℕ) : x ^ i * y ^ j * D.Z ^ l ∈ 𝒜 (2*i + 3*j + l) := by
  simpa [nsmul_eq_mul, Nat.mul_comm] using
    (SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.pow_mem_graded i hx)
      (SetLike.pow_mem_graded j hy)) (D.Z_pow_mem l))

private theorem monomial_order (D : Data 𝒜 1) {x y : A} (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3)
    (hxo : D.ord x = 0) (hyo : D.ord y = 0) (i j l : ℕ) :
    D.ord (x ^ i * y ^ j * D.Z ^ l) = l := by
  rw [D.ord_mul (SetLike.mul_mem_graded (SetLike.pow_mem_graded i hx) (SetLike.pow_mem_graded j hy))
    (D.Z_pow_mem l), D.ord_mul (SetLike.pow_mem_graded i hx) (SetLike.pow_mem_graded j hy),
    D.ord_pow hx, D.ord_pow hy, hxo, hyo, D.ord_Z_pow]
  simp

/-- In degree six the two order-zero monomials cancel to leading order with a
nonzero coefficient. Division by the canonical section leaves a degree-five element.
This argument also applies to an integral singular genus-one curve. -/
theorem exists_leading_cubic_coefficient (D : Data 𝒜 1) {x y : A}
    (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3) (hxo : D.ord x = 0) (hyo : D.ord y = 0) :
    ∃ c : k, c ≠ 0 ∧ ∃ b ∈ 𝒜 5, y ^ 2 = c • (x ^ 3) + D.Z * b := by
  have hx3 : x ^ 3 ∈ 𝒜 6 := SetLike.pow_mem_graded 3 hx
  have hy2 : y ^ 2 ∈ 𝒜 6 := SetLike.pow_mem_graded 2 hy
  have hX : D.ord (x ^ 3) = 0 := by rw [D.ord_pow hx, hxo, mul_zero]
  have hY : D.ord (y ^ 2) = 0 := by rw [D.ord_pow hy, hyo, mul_zero]
  obtain ⟨c, hc⟩ := D.exists_lt_ord_sub hy2 hx3 (D.ne_zero_of_ord_eq (v := 0) hX) (hY.trans hX.symm)
  have hn : c ≠ 0 := by rintro rfl; simpa using hc
  rw [hY] at hc
  obtain ⟨b,hb,he⟩ := D.exists_eq_Z_pow_mul (m := 5) (j := 1)
    (sub_mem hy2 ((𝒜 _).smul_mem c hx3)) (by simpa using Order.add_one_le_of_lt hc)
  refine ⟨c, hn, b, hb, ?_⟩
  rw [pow_one] at he
  rw [← he]
  abel

/-- The degree-two and degree-three generators may be changed by higher-order terms.
Their normal monomials stay independent as long as both generators have order zero. -/
theorem linearIndependent_normal_monomials (D : Data 𝒜 1) {x y : A} (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3)
    (hxo : D.ord x = 0) (hyo : D.ord y = 0) :
    LinearIndependent k (fun t : {p : ℕ × ℕ × ℕ // p.2.1 ≤ 1} =>
      x ^ t.1.1 * y ^ t.1.2.1 * D.Z ^ t.1.2.2) := by
  apply D.linearIndependent_of_ord _ (fun t => 2*t.1.1 + 3*t.1.2.1 + t.1.2.2)
  · intro t
    exact monomial_mem D hx hy _ _ _
  · intro t
    exact D.ne_zero_of_ord_eq (monomial_order D hx hy hxo hyo _ _ _)
  · rintro ⟨⟨i,j,l⟩,hj⟩ ⟨⟨i',j',l'⟩,hj'⟩ hd hv
    change 2*i + 3*j + l = 2*i' + 3*j' + l' at hd
    change D.ord (x^i*y^j*D.Z^l) = D.ord (x^i'*y^j'*D.Z^l') at hv
    rw [monomial_order D hx hy hxo hyo, monomial_order D hx hy hxo hyo] at hv
    have hl : l = l' := by exact_mod_cast hv
    change j ≤ 1 at hj
    change j' ≤ 1 at hj'
    have hi : i = i' := by omega
    have hjj : j = j' := by omega
    subst_vars
    rfl

/-- Any order-zero generators in degrees two and three span in all homogeneous degrees. -/
theorem span_normal_monomials (D : Data 𝒜 1) {x y : A} (hx : x ∈ 𝒜 2) (hy : y ∈ 𝒜 3)
    (hxo : D.ord x = 0) (hyo : D.ord y = 0) (m : ℕ) :
    𝒜 m = Submodule.span k {b : A | ∃ i j l : ℕ,
      j ≤ 1 ∧ 2*i + 3*j + l = m ∧ b = x ^ i * y ^ j * D.Z ^ l} := by
  let S : Set A := {b | ∃ i j l : ℕ, j ≤ 1 ∧ 2*i + 3*j + l = m ∧ b = x^i*y^j*D.Z^l}
  have hS : S ⊆ 𝒜 m := by
    rintro b ⟨i,j,l,_,hd,rfl⟩
    exact hd ▸ monomial_mem D hx hy i j l
  refine le_antisymm ?_ (Submodule.span_le.2 hS)
  intro a ha
  apply (Submodule.span_mono (s := {b ∈ S | 0 ≤ D.ord b}) (t := S) (fun _ hb => hb.1))
  refine D.mem_span_of_ord S hS 0 ?_ ha (by simp)
  intro b hb hn _
  obtain ⟨v, hv, hvm⟩ := D.exists_ord_eq hb hn
  simp only [one_mul] at hvm
  have hgap : m = 0 ∨ v ≠ m - 1 := (Nat.eq_zero_or_pos m).imp_right fun hpos => by
    simpa only [one_mul] using
      ((exists_ord_eq_iff D (by decide) hpos v).1 ⟨b,hb,hn,hv⟩).2
  have hmono (i j : ℕ) (hj : j ≤ 1) (hd : 2*i + 3*j + v = m) :
      ∃ c ∈ S, D.ord c = D.ord b :=
    ⟨_, ⟨i,j,v,hj,hd,rfl⟩, (monomial_order D hx hy hxo hyo i j v).trans hv.symm⟩
  by_cases hp : (m-v) % 2 = 0
  · exact hmono ((m-v)/2) 0 (by decide) (by omega)
  · exact hmono ((m-v-3)/2) 1 (by decide) (by omega)

/-- Degree-one polarizations on integral arithmetic-genus-one curves have a weighted monomial
basis in every degree. The hypotheses are the native genus-one section ring data at a regular
rational Cartier point. The two new sections have degrees two and three, respectively. -/
theorem exists_weighted_monomial_basis (D : Data 𝒜 1) :
    ∃ x ∈ 𝒜 2, ∃ y ∈ 𝒜 3,
      D.ord x = 0 ∧ D.ord y = 0 ∧
      (∀ m : ℕ, 𝒜 m = Submodule.span k {b : A | ∃ i j l : ℕ,
          j ≤ 1 ∧ 2*i + 3*j + l = m ∧ b = x ^ i * y ^ j * D.Z ^ l}) ∧
      LinearIndependent k (fun t : {p : ℕ × ℕ × ℕ // p.2.1 ≤ 1} =>
        x ^ t.1.1 * y ^ t.1.2.1 * D.Z ^ t.1.2.2) := by
  obtain ⟨x, hx, _, hxo⟩ := (exists_ord_eq_iff D (by decide) (m := 2) (by decide) 0).2
    (by decide)
  obtain ⟨y, hy, _, hyo⟩ := (exists_ord_eq_iff D (by decide) (m := 3) (by decide) 0).2
    (by decide)
  refine ⟨x, hx, y, hy, hxo, hyo, ?_, ?_⟩
  · exact span_normal_monomials D hx hy hxo hyo
  · exact linearIndependent_normal_monomials D hx hy hxo hyo

end FanoThreefolds.DegreeOnePreparation.GenusOneDegreeOne
