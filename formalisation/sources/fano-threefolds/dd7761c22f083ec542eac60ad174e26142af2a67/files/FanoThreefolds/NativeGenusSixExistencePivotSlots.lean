import FanoThreefolds.NativeGenusSixExistenceModel

open MvPolynomial
universe u v w
namespace FanoThreefolds.PanelE.GenusSix.Existence

noncomputable section

namespace Pivot

variable {τ : Type*} {ι : Type*}

/-- Coefficients left free after one pivot per equation has been chosen. -/
abbrev Free (p : ι ↪ τ) := {t : τ // t ∉ Set.range p}

/-- Include the chart variables and the unsolved coefficients in the original tower. -/
def includeFree (k : Type u) [CommRing k] (σ : Type v) (p : ι ↪ τ) :
    MvPolynomial (σ ⊕ Free p) k →ₐ[k] MvPolynomial σ (MvPolynomial τ k) :=
  aeval (Sum.elim X fun t => C (X t.val))

theorem includeFree_chart {k : Type u} [CommRing k] {σ : Type v} (p : ι ↪ τ)
    (f : MvPolynomial σ k) :
    includeFree k σ p (rename Sum.inl f) = MvPolynomial.map C f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, MvPolynomial.algHom_C, map_C]
    rfl
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, rename_X, map_X]
    simp [includeFree]

theorem coefficient_mem {k : Type u} [CommRing k] {σ : Type v} (p : ι ↪ τ)
    (t : τ) (ht : t ∉ Set.range p) :
    C (X t) ∈ (includeFree k σ p).range :=
  ⟨X (.inr ⟨t, ht⟩), by simp [includeFree]⟩

end Pivot

abbrev Equation := Fin 3 ⊕ Unit

variable {n : ℕ} {σ : Type v}

/-- The same four equations over a coefficient ring and over any specializing field. -/
def chartEquations {R : Type u} [CommRing R] (a : Index n → R)
    (column : Fin n → Fin 11) (v : Fin 11 → MvPolynomial σ R) :
    Equation → MvPolynomial σ R :=
  Sum.elim (fun i => ∑ j : Fin n, C (a (.inl (i,j))) * v (column j))
    (fun _ => ∑ t : QuadIndex, C (a (.inr t)) * (v t.val.1 * v t.val.2))

theorem map_chartEquations {R : Type u} [CommRing R] {S : Type w} [CommRing S]
    (φ : R →+* S) (a : Index n → R) (column : Fin n → Fin 11)
    (v : Fin 11 → MvPolynomial σ R) (i : Equation) :
    MvPolynomial.map φ (chartEquations a column v i) =
      chartEquations (φ ∘ a) column (MvPolynomial.map φ ∘ v) i := by
  cases i <;> simp only [chartEquations, Sum.elim_inl, Sum.elim_inr, map_sum,
    map_mul, map_C, Function.comp_apply]

def squareSlot (l : Fin 11) : QuadIndex := ⟨(l,l), le_rfl⟩

/-- Ordinary charts take j = b.succ and special charts take j = b. In each case
the square belongs to the same normalized direction as the three row pivots. -/
def pivotSlots (column : Fin n → Fin 11) (j : Fin n) : Equation ↪ Index n where
  toFun := Sum.elim (fun i => .inl (i,j)) fun _ => .inr (squareSlot (column j))
  inj' := by
    rintro (i | ⟨⟩) (l | ⟨⟩) h <;> simp_all

variable {k : Type u} [CommRing k]

def universalEquations (column : Fin n → Fin 11) (v : Fin 11 → MvPolynomial σ k) :
    Equation → MvPolynomial σ (MvPolynomial (Index n) k) :=
  chartEquations X column (MvPolynomial.map C ∘ v)

/-- Each equation is its own coefficient variable plus a polynomial involving only
the chart variables and the complement of all four solved slots. -/
theorem universalEquations_split (column : Fin n → Fin 11) (j : Fin n)
    (v : Fin 11 → MvPolynomial σ k) (hv : v (column j) = 1) :
    let p := pivotSlots column j
    ∃ r : Equation → MvPolynomial (σ ⊕ Pivot.Free p) k, ∀ i,
      universalEquations column v i = C (X (p i)) + Pivot.includeFree k σ p (r i) := by
  classical
  intro p
  let μ := Pivot.includeFree k σ p
  let w := MvPolynomial.map (C : k →+* MvPolynomial (Index n) k) ∘ v
  have pivot : w (column j) = 1 := by simp [w, hv]
  have coord (l : Fin 11) : w l ∈ μ.range :=
    ⟨rename Sum.inl (v l), Pivot.includeFree_chart p (v l)⟩
  have split (i : Equation) : ∃ r, universalEquations column v i = C (X (p i)) + μ r := by
    cases i with
    | inl i =>
      let f := fun t : Fin n => C (X (Sum.inl (i,t) : Index n)) * w (column t)
      have rem : ∑ t ∈ Finset.univ.erase j, f t ∈ μ.range := by
        apply sum_mem
        intro t ht
        apply μ.range.mul_mem _ (coord _)
        apply Pivot.coefficient_mem
        rintro ⟨l | ⟨⟩, h⟩
        · have e : (l,j) = (i,t) := Sum.inl.inj h
          exact (Finset.mem_erase.mp ht).1 (congrArg Prod.snd e).symm
        · change (Sum.inr _ : Index n) = Sum.inl _ at h
          contradiction
      obtain ⟨r, hr⟩ := rem
      refine ⟨r, ?_⟩
      change (∑ t, f t) = _ + _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← hr]
      change C (X (p (.inl i))) * w (column j) + _ = _
      rw [pivot, mul_one]
      rfl
    | inr u =>
      let q := squareSlot (column j)
      let f := fun t : QuadIndex => C (X (Sum.inr t : Index n)) * (w t.val.1 * w t.val.2)
      have rem : ∑ t ∈ Finset.univ.erase q, f t ∈ μ.range := by
        apply sum_mem
        intro t ht
        apply μ.range.mul_mem _ (μ.range.mul_mem (coord _) (coord _))
        apply Pivot.coefficient_mem
        rintro ⟨l | ⟨⟩, h⟩
        · change (Sum.inl _ : Index n) = Sum.inr _ at h
          contradiction
        · have e : q = t := Sum.inr.inj h
          exact (Finset.mem_erase.mp ht).1 e.symm
      obtain ⟨r, hr⟩ := rem
      refine ⟨r, ?_⟩
      change (∑ t, f t) = _ + _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), ← hr]
      change C (X (p (.inr u))) * (w (column j) * w (column j)) + _ = _
      rw [pivot, mul_one, mul_one]
      rfl
  exact ⟨fun i => (split i).choose, fun i => (split i).choose_spec⟩

end
end FanoThreefolds.PanelE.GenusSix.Existence
