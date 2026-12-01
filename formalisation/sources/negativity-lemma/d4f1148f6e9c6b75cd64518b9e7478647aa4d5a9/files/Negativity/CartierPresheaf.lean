import Negativity.CartierMeromorphicSections

/-!
The fractional-ideal sheaf of a genuine Cartier presentation, inside the
meromorphic module sheaf. Rank-one local freeness remains a separate proof.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

/-- The pointwise Cartier fractional-ideal submodule on every open. On the
empty open this is the whole (unique) section module. -/
def CartierPresentation.meromorphicPresheafSubmodule
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    (meromorphicSheaf Y).val.Submodule := by
  classical
  refine {
    obj := fun U => if h : Nonempty U.unop then
      letI := h
      P.meromorphicSectionsSubmodule U.unop
    else ⊤
    map := ?_ }
  intro U V f
  intro s hs
  by_cases hV : Nonempty V.unop
  · have hU : Nonempty U.unop := by
      obtain ⟨v⟩ := hV
      exact ⟨⟨v.1, f.unop.le v.2⟩⟩
    change (meromorphicSheaf Y).presheaf.map f s ∈
      (if h : Nonempty V.unop then
        letI := h
        P.meromorphicSectionsSubmodule V.unop
      else ⊤)
    simp only [dite_eq_left hV]
    have hs' : s ∈ P.meromorphicSectionsSubmodule U.unop := by
      simp [hU] at hs
      exact hs
    exact P.meromorphicSectionsSubmodule_map f.unop hs'
  · change (meromorphicSheaf Y).presheaf.map f s ∈
      (if h : Nonempty V.unop then
        letI := h
        P.meromorphicSectionsSubmodule V.unop
      else ⊤)
    simp only [dite_eq_right hV, Submodule.mem_top]

/-- The Cartier fractional-ideal submodule satisfies the sheaf condition,
because its membership is tested at every point of the open. -/
def CartierPresentation.meromorphicSheafSubmodule
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    (meromorphicSheaf Y).Submodule where
  toSubmodule := P.meromorphicPresheafSubmodule
  isSheaf := by
    intro U s hcover
    classical
    by_cases hU : Nonempty U.unop
    · have hs : s ∈ P.meromorphicSectionsSubmodule U.unop := by
        intro x hx
        obtain ⟨V, f, hf, hxV⟩ := hcover x hx
        have hV : Nonempty V := ⟨⟨x, hxV⟩⟩
        have hlocal : (meromorphicSheaf Y).presheaf.map f.op s ∈
            P.meromorphicSectionsSubmodule V := by
          change (meromorphicSheaf Y).presheaf.map f.op s ∈
            (P.meromorphicPresheafSubmodule).obj (.op V) at hf
          simp [meromorphicPresheafSubmodule, hV] at hf
          exact hf
        have hvalue := meromorphicSectionValue_restrict Y f s
        change meromorphicSectionValue Y U.unop s * P.equation x ∈
          stalkRegularSubring Y x
        rw [← hvalue]
        exact hlocal x hxV
      change s ∈ (P.meromorphicPresheafSubmodule).obj U
      simp [meromorphicPresheafSubmodule, hU]
      exact hs
    · change s ∈ (P.meromorphicPresheafSubmodule).obj U
      simp [meromorphicPresheafSubmodule, hU]

/-- The associated module sheaf `O(D)` for an explicit Cartier presentation.
The pointwise fractional-ideal condition and the sheaf condition are proved
above; its rank-one local freeness is the next dependency. -/
def CartierPresentation.associatedModuleSheaf
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) : Y.Modules :=
  P.meromorphicSheafSubmodule.toSheafOfModules

/-- On each Cartier chart, the inverse local equation is a section of the
associated fractional-ideal sheaf. -/
theorem CartierPresentation.inverseEquation_mem
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) (y : Y) :
    letI : Nonempty (P.chart y) := ⟨⟨y, P.mem_chart y⟩⟩
    meromorphicSectionOfValue Y (P.chart y) (P.equation y)⁻¹ ∈
      P.meromorphicSectionsSubmodule (P.chart y) := by
  letI : Nonempty (P.chart y) := ⟨⟨y, P.mem_chart y⟩⟩
  intro x hx
  change meromorphicSectionValue Y (P.chart y)
      (meromorphicSectionOfValue Y (P.chart y) (P.equation y)⁻¹) *
        P.equation x ∈ stalkRegularSubring Y x
  rw [meromorphicSectionValue_ofValue]
  rw [inv_mul_eq_div]
  exact (P.transition x y x (P.mem_chart x) hx).mem_stalkRegularSubring

end Negativity
