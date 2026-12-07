import DelPezzo.GeneralPositionOpenChartFamily
import DelPezzo.GeneralPositionOpenChartOrder
import DelPezzo.GeneralPositionOpenIndices
import DelPezzo.GeneralPositionOpenLinearRows

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (dehomCoeff)

universe u
namespace DelPezzo.PlaneConfiguration
noncomputable section
variable (k : Type u) [Field k] {r : ℕ} (c : Fin r → Fin 3)

/-- The chart families cover all scheme points, with no closedness or ground-field
rationality assumption on the point in the fibre product. -/
theorem exists_patch_at (x : (space k r).left) : ∃ b : Fin r → Fin 3, x ∈ patch k b := by
  classical
  have pivot (j : Fin r) : ∃ i : Fin 3, (projection k r j).left x ∈ pivotOpen k i := by
    apply Opens.mem_iSup.mp
    rw [show (⨆ i : Fin 3, pivotOpen k i) = ⊤ from Stacks.ProjectiveChart.iSup_basicOpen_X_eq_top k 2]
    trivial
  refine ⟨fun j => (pivot j).choose, ?_⟩
  rw [patch, ← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  exact fun j => (pivot j).choose_spec

def valuesOpen (d : ℕ) (I : Finset (Fin r)) : (patch k c).toScheme.Opens :=
  formRankOpen k (patchBase k c) d (fun (j : I) F =>
    patchPolynomial k c j (dehomCoeff k (c j) F.val))

private def jetRows (j : Fin r) :
    (Fin r ⊕ Fin 2) → polyGrading k 2 3 → Γ((patch k c).toScheme, ⊤) :=
  Sum.elim (fun n F => patchPolynomial k c n (dehomCoeff k (c n) F.val))
    (fun z F => patchPolynomial k c j (pderiv z (dehomCoeff k (c j) F.val)))

def cubicJetOpen (j : Fin r) : (patch k c).toScheme.Opens :=
  formRankOpen k (patchBase k c) 3 (jetRows k c j)

variable (q : Fin r → Point k) (t : base k ⟶ (patch k c).toScheme)
    (ht : t ≫ (patch k c).ι = (pack k r q).left)
    (hp : ∀ j, value k (q j) ∈ pivotOpen k (c j))

include ht in
private theorem patch_base_triangle : t ≫ patchBase k c = 𝟙 _ := by
  rw [patchBase, ← Category.assoc, ht]
  exact Over.w (pack k r q)

include ht hp in
theorem mem_valuesOpen (d : ℕ) (I : Finset (Fin r)) :
    t (IsLocalRing.closedPoint k) ∈ valuesOpen k c d I ↔ independentValues k q d I := by
  let L (j : I) := valueRow (d := d) k (c j) (chartCoords k (q j) (c j) (hp j))
  unfold valuesOpen
  rw [mem_formRankOpen k _ _ _ t (patch_base_triangle k c q t ht) L
    (fun j F => (pointEval_patchPolynomial k c q t ht hp j _).trans (valueRow_apply ..).symm)]
  have eqn (F : polyGrading k 2 d) (j : I) :
      value k (q j) ∈ (planeEquationIdeal k F).support ↔ L j F = 0 := by
    simpa only [L, valueRow_apply] using
      mem_planeEquation_support_iff_eval k (q j) (c j) (hp j)
        (chartPrime_asIdeal k (q j) (c j) (hp j)) F
  constructor
  · intro h F hF
    exact h F fun j => (eqn F j).1 (hF j j.property)
  · intro h F hF
    exact h F fun j hj => (eqn F ⟨j,hj⟩).2 (hF ⟨j,hj⟩)

include ht hp in
theorem mem_cubicJetOpen (j : Fin r) :
    t (IsLocalRing.closedPoint k) ∈ cubicJetOpen k c j ↔ independentCubicJet k q j := by
  let a (n : Fin r) := chartCoords k (q n) (c n) (hp n)
  let L : Fin r ⊕ Fin 2 → (polyGrading k 2 3 →ₗ[k] k) :=
    Sum.elim (fun n => valueRow k (c n) (a n)) (fun z => partialRow k (c j) (a j) z)
  have spec (e : Fin r ⊕ Fin 2) (F : polyGrading k 2 3) :
      pointEval t (jetRows k c j e F) = L e F := by
    cases e with
    | inl n => exact (pointEval_patchPolynomial k c q t ht hp n _).trans (valueRow_apply ..).symm
    | inr z => exact (pointEval_patchPolynomial k c q t ht hp j _).trans (partialRow_apply ..).symm
  unfold cubicJetOpen
  rw [mem_formRankOpen k _ _ _ t (patch_base_triangle k c q t ht) L spec]
  have val (F : polyGrading k 2 3) (n : Fin r) :
      value k (q n) ∈ (planeEquationIdeal k F).support ↔ L (.inl n) F = 0 := by
    exact (mem_planeEquation_support_iff_eval k (q n) (c n) (hp n)
      (chartPrime_asIdeal k (q n) (c n) (hp n)) F).trans (by simp only [L, Sum.elim_inl, a, valueRow_apply])
  have jet (F : polyGrading k 2 3) :
      (planeEquationIdeal k F).stalkIdeal (value k (q j)) ≤
        IsLocalRing.maximalIdeal ((plane k).left.presheaf.stalk (value k (q j))) ^ 2 ↔
        L (.inl j) F = 0 ∧ ∀ z, L (.inr z) F = 0 := by
    simpa only [L, a, Sum.elim_inl, Sum.elim_inr, valueRow_apply, partialRow_apply] using
      planeEquation_stalk_le_sq_iff_evalJet k (q j) (c j) (hp j)
        (chartPrime_asIdeal k (q j) (c j) (hp j)) F
  constructor
  · intro h F hv hd
    apply h F
    intro e
    cases e with
    | inl n => exact (val F n).1 (hv n)
    | inr z => exact ((jet F).1 hd).2 z
  · intro h F hz
    exact h F (fun n => (val F n).2 (hz (.inl n))) ((jet F).2 ⟨hz (.inl j), fun z => hz (.inr z)⟩)

def allValuesOpen (d n : ℕ) : (patch k c).toScheme.Opens :=
  ⨅ I : {I : Finset (Fin r) // I.card = n}, valuesOpen k c d I.val

include ht hp in
private theorem mem_allValuesOpen (d n : ℕ) :
    t (IsLocalRing.closedPoint k) ∈ allValuesOpen k c d n ↔
      ∀ I : Finset (Fin r), I.card = n → independentValues k q d I := by
  classical
  unfold allValuesOpen
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  constructor
  · intro h I hI
    exact (mem_valuesOpen k c q t ht hp d I).1 (h ⟨I,hI⟩)
  · intro h I
    exact (mem_valuesOpen k c q t ht hp d I.val).2 (h I.val I.property)

def patchGood : (patch k c).toScheme.Opens :=
  allValuesOpen k c 1 3 ⊓ (allValuesOpen k c 2 6 ⊓
    if r = 8 then ⨅ j, cubicJetOpen k c j else ⊤)

def indexedConditions (q : Fin r → Point k) : Prop :=
  (∀ I : Finset (Fin r), I.card = 3 → independentValues k q 1 I) ∧
  (∀ I : Finset (Fin r), I.card = 6 → independentValues k q 2 I) ∧
  (r = 8 → ∀ j, independentCubicJet k q j)

include ht hp in
theorem mem_patchGood : t (IsLocalRing.closedPoint k) ∈ patchGood k c ↔ indexedConditions k q := by
  classical
  change (_ ∈ allValuesOpen k c 1 3 ∧ _ ∈ allValuesOpen k c 2 6 ∧
    _ ∈ (if r = 8 then ⨅ j, cubicJetOpen k c j else ⊤)) ↔ _
  unfold indexedConditions
  rw [mem_allValuesOpen k c q t ht hp, mem_allValuesOpen k c q t ht hp]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases h8 : r = 8
  · rw [if_pos h8, ← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    exact ⟨fun h _ j => (mem_cubicJetOpen k c q t ht hp j).1 (h j),
      fun h j => (mem_cubicJetOpen k c q t ht hp j).2 (h h8 j)⟩
  · simp [h8]

end
end DelPezzo.PlaneConfiguration
