import DelPezzo.GeneralPositionOpenProposal

open AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace DelPezzo.PlaneConfiguration
noncomputable section
variable (k : Type u) [Field k] {r : ℕ}

/-- Value conditions on a subset of the *indices* kill every form of degree d. -/
def independentValues (q : Fin r → Point k) (d : ℕ) (I : Finset (Fin r)) : Prop :=
  ∀ F : polyGrading k 2 d, (∀ i ∈ I, value k (q i) ∈ (planeEquationIdeal k F).support) → F = 0

def independentCubicJet (q : Fin r → Point k) (j : Fin r) : Prop :=
  ∀ F : polyGrading k 2 3, (∀ i, value k (q i) ∈ (planeEquationIdeal k F).support) →
    (planeEquationIdeal k F).stalkIdeal (value k (q j)) ≤
      IsLocalRing.maximalIdeal ((plane k).left.presheaf.stalk (value k (q j))) ^ 2 → F = 0

private theorem all_subsets_value_iff (q : Fin r → Point k) (d n : ℕ)
    (inj : Function.Injective (fun i => value k (q i))) :
    (∀ F : polyGrading k 2 d, (F : MvPolynomial (Fin 3) k) ≠ 0 →
      ∀ T ⊆ markedSet k q, T.card = n → ¬ ∀ p ∈ T, p ∈ (planeEquationIdeal k F).support) ↔
    ∀ I : Finset (Fin r), I.card = n → independentValues k q d I := by
  classical
  let x := fun i => value k (q i)
  constructor
  · intro h I hI F hv
    by_contra hn
    have hn' : (F : MvPolynomial (Fin 3) k) ≠ 0 := fun hz => hn (Subtype.ext hz)
    apply h F hn' (I.image x) (Finset.image_subset_image (Finset.subset_univ I))
      ((Finset.card_image_of_injective I inj).trans hI)
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hv i hi
  · intro h F hn T hT hc hv
    obtain ⟨I, hi⟩ := Finset.subset_univ_image_iff.mp (show T ⊆ Finset.univ.image x from hT)
    have hI : I.card = n := (Finset.card_image_of_injective I inj).symm.trans
      ((congrArg Finset.card hi).trans hc)
    have hz := h I hI F fun i hm => hv _ (hi ▸ Finset.mem_image_of_mem x hm)
    exact hn (congrArg Subtype.val hz)

theorem generalPosition_iff_indexed (q : Fin r → Point k)
    (inj : Function.Injective (fun i => value k (q i))) :
    PlaneGeneralPosition k (markedSet k q) ↔
      (∀ I : Finset (Fin r), I.card = 3 → independentValues k q 1 I) ∧
      (∀ I : Finset (Fin r), I.card = 6 → independentValues k q 2 I) ∧
      (r = 8 → ∀ j, independentCubicJet k q j) := by
  unfold PlaneGeneralPosition
  refine and_congr (all_subsets_value_iff k q 1 3 inj) (and_congr (all_subsets_value_iff k q 2 6 inj) ?_)
  rw [card_markedSet k q inj]
  constructor
  · intro h hr j F hv hd
    by_contra hn
    apply h hr F (fun hz => hn (Subtype.ext hz)) _ (value k (q j)) ((mem_markedSet k q _).2 ⟨j,rfl⟩) hd
    intro p hp
    obtain ⟨i,rfl⟩ := (mem_markedSet k q p).1 hp
    exact hv i
  · intro h hr F hn hv p hp hd
    obtain ⟨j,rfl⟩ := (mem_markedSet k q p).1 hp
    exact hn (congrArg Subtype.val (h hr j F
      (fun i => hv _ ((mem_markedSet k q _).2 ⟨i,rfl⟩)) hd))

theorem generalPosition_of_subset {S T : Finset (plane k).left}
    (hST : S ⊆ T) (hT : T.card ≤ 8) (h : PlaneGeneralPosition k T) :
    PlaneGeneralPosition k S := by
  refine ⟨fun F hn A ha n => h.1 F hn A (Finset.Subset.trans ha hST) n,
    fun F hn A ha n => h.2.1 F hn A (Finset.Subset.trans ha hST) n, ?_⟩
  intro hS
  have he : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
  subst T
  exact h.2.2 hS

end
end DelPezzo.PlaneConfiguration
