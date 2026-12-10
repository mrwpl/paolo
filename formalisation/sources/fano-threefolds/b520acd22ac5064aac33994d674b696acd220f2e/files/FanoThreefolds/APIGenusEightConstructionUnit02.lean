import FanoThreefolds.APIGenusEightConstructionUnit46
import Mathlib.Tactic.LinearCombination

open AlgebraicGeometry
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
variable {R : Type*} [CommRing R]

theorem entries_minors (M : Matrix (Fin 2) (Fin 6) R) (a b : Fin 6) :
    entries (matrixMinors M) a b = minor M a b := by
  have h : ∀ a b : Fin 6, a < b → (pairs (ix a b)).val = (a,b) := by decide
  rcases lt_trichotomy a b with hab|rfl|hba
  · simp only [entries, if_pos hab, minor_plus, h a b hab]
  · simp [minor]
  · simp [entries, asymm hba, hba, minor_plus, h b a hba, minor]

theorem fifteen_on_minors (M : Matrix (Fin 2) (Fin 6) R) (i : Fin 15) : fifteen (matrixMinors M) i = 0 := by
  simp only [fifteen, pf, entries_minors, minor]; ring

/-- Pass from the fifteen frozen relations to arbitrary oriented quadruples by sorting. -/
theorem pf_zero (p : Fin 15 → R) (h : ∀ i, fifteen p i = 0) (a b c d : Fin 6) : pf p a b c d = 0 := by
  have sorted : ∀ a b c d : Fin 6, a < b → b < c → c < d → ∃ i, quad i = (a,b,c,d) := by decide
  have s (a b c d : Fin 6) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : pf p a b c d = 0 := by
    rcases hab.lt_or_eq with hab|rfl
    case inr => simp [pf] <;> ring
    rcases hbc.lt_or_eq with hbc|rfl
    case inr => simp [pf]
    rcases hcd.lt_or_eq with hcd|rfl
    case inr => simp [pf] <;> ring
    obtain ⟨i,hi⟩ := sorted _ _ _ _ hab hbc hcd
    simpa [fifteen, hi] using h i
  have x (a b c d : Fin 6) (hz : pf p b a c d = 0) : pf p a b c d = 0 := by
    unfold pf at *; rw [entries_skew p a b] at hz; linear_combination -hz
  have y (a b c d : Fin 6) (hz : pf p a c b d = 0) : pf p a b c d = 0 := by
    unfold pf at *; rw [entries_skew p b c] at hz; linear_combination -hz
  have z (a b c d : Fin 6) (hz : pf p a b d c = 0) : pf p a b c d = 0 := by
    unfold pf at *; rw [entries_skew p c d] at hz; linear_combination -hz
  have insert₄ (a b c d : Fin 6) (h₁ : a ≤ b) (h₂ : b ≤ c) : pf p a b c d = 0 := by
    rcases le_total c d with h₃|h₃
    · exact s _ _ _ _ h₁ h₂ h₃
    apply z; rcases le_total b d with h₄|h₄
    · exact s _ _ _ _ h₁ h₄ h₃
    apply y; rcases le_total a d with h₅|h₅
    · exact s _ _ _ _ h₅ h₄ h₂
    exact x _ _ _ _ (s _ _ _ _ h₅ h₁ h₂)
  have insert₃ (a b c d : Fin 6) (h₁ : a ≤ b) : pf p a b c d = 0 := by
    rcases le_total b c with h₂|h₂
    · exact insert₄ _ _ _ _ h₁ h₂
    apply y; rcases le_total a c with h₃|h₃
    · exact insert₄ _ _ _ _ h₃ h₂
    exact x _ _ _ _ (insert₄ _ _ _ _ h₃ h₁)
  rcases le_total a b with h₁|h₁
  · exact insert₃ _ _ _ _ h₁
  exact x _ _ _ _ (insert₃ _ _ _ _ h₁)

def normalizedMatrix (p : Fin 15 → R) (t : Fin 15) : Matrix (Fin 2) (Fin 6) R :=
  ![fun v => entries p v (pairs t).val.2, fun v => entries p (pairs t).val.1 v]

theorem normalized_pivot (p : Fin 15 → R) (t : Fin 15) (ht : p t = 1) (a b : Fin 2) :
    normalizedMatrix p t a (plus t b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> first | exact (entries_pair p t).trans ht | exact entries_self p _

theorem normalized_minors (p : Fin 15 → R) (t : Fin 15) (ht : p t = 1)
    (h : ∀ i, fifteen p i = 0) : matrixMinors (normalizedMatrix p t) = p := by
  funext q
  rw [minor_plus]
  let a := (pairs t).val.1
  let b := (pairs t).val.2
  let c := (pairs q).val.1
  let d := (pairs q).val.2
  have rel := pf_zero p h a b c d
  unfold pf at rel
  rw [show entries p a b = 1 from (entries_pair p t).trans ht, show entries p c d = p q from entries_pair p q, one_mul] at rel
  change entries p c b * entries p a d - entries p d b * entries p a c = p q
  rw [entries_skew p b c, entries_skew p b d]; linear_combination -rel

def pivotCoords (p : Fin 15 → R) (t : Fin 15) : Grassmannian.ChartIndex.{u} (k := 4) (n := 6) (plus t) → R :=
  fun a => normalizedMatrix p t a.down.2 a.down.1.val

theorem chartMatrix_recovered (p : Fin 15 → R) (t : Fin 15) (ht : p t = 1) :
    Grassmannian.chartMatrix (k := 4) (n := 6) (plus t) (pivotCoords.{u} p t) = normalizedMatrix p t := by
  ext a b
  by_cases hb : b ∈ Set.range (plus t)
  · obtain ⟨q, rfl⟩ := hb
    rw [Grassmannian.chartMatrix_apply_self, normalized_pivot p t ht]
  · rw [Grassmannian.chartMatrix_apply_of_notMem _ _ _ hb]; rfl

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
