import Negativity.ProjectivitySemanticStacksGenericStalk

/-! The generic stalk of the project's meromorphic-function sheaf is its
function field, with the actual module structure inherited from the
structure-sheaf stalk. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

def meromorphicGenericGerm (Y : Scheme.{u}) [IsIntegral Y]
    (v : Y.functionField) :
    (meromorphicSheaf Y).presheaf.stalk (genericPoint Y) := by
  letI : Nonempty (⊤ : Y.Opens) :=
    ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
  exact (meromorphicSheaf Y).presheaf.germ ⊤ (genericPoint Y)
    (Set.mem_univ _) (meromorphicSectionOfValue Y ⊤ v)

theorem meromorphicGenericGerm_eq_germ
    (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) (hηU : genericPoint Y ∈ U) (v : Y.functionField) :
    letI : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
    meromorphicGenericGerm Y v =
      (meromorphicSheaf Y).presheaf.germ U (genericPoint Y) hηU
        (meromorphicSectionOfValue Y U v) := by
  letI : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
  letI : Nonempty (⊤ : Y.Opens) :=
    ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
  unfold meromorphicGenericGerm
  rw [← (meromorphicSheaf Y).presheaf.germ_res_apply
    (homOfLE le_top) (genericPoint Y) hηU
    (meromorphicSectionOfValue Y ⊤ v)]
  congr 1

theorem meromorphicGenericGerm_bijective
    (Y : Scheme.{u}) [IsIntegral Y] :
    Function.Bijective (meromorphicGenericGerm Y) := by
  constructor
  · intro v w h
    letI : Nonempty (⊤ : Y.Opens) :=
      ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
    have h' : (meromorphicSheaf Y).presheaf.germ ⊤ (genericPoint Y)
        (Set.mem_univ _) (meromorphicSectionOfValue Y ⊤ v) =
      (meromorphicSheaf Y).presheaf.germ ⊤ (genericPoint Y)
        (Set.mem_univ _) (meromorphicSectionOfValue Y ⊤ w) := h
    obtain ⟨W, hηW, iV, iW, heq⟩ :=
      (meromorphicSheaf Y).presheaf.germ_eq (genericPoint Y)
        (Set.mem_univ _) (Set.mem_univ _) _ _ h'
    haveI : Nonempty W := ⟨⟨genericPoint Y, hηW⟩⟩
    have heqval := congrArg (meromorphicSectionValue Y W) heq
    rw [meromorphicSectionValue_restrict,
      meromorphicSectionValue_restrict,
      meromorphicSectionValue_ofValue,
      meromorphicSectionValue_ofValue] at heqval
    exact heqval
  · intro t
    obtain ⟨U, hηU, s, rfl⟩ :=
      (meromorphicSheaf Y).presheaf.exists_germ_eq t
    haveI : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
    refine ⟨meromorphicSectionValue Y U s, ?_⟩
    rw [meromorphicGenericGerm_eq_germ Y U hηU]
    congr 1
    apply meromorphicSectionValue_injective Y U
    rw [meromorphicSectionValue_ofValue]

theorem meromorphicGenericGerm_add
    (Y : Scheme.{u}) [IsIntegral Y] (v w : Y.functionField) :
    meromorphicGenericGerm Y (v + w) =
      meromorphicGenericGerm Y v + meromorphicGenericGerm Y w := by
  letI : Nonempty (⊤ : Y.Opens) :=
    ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
  have hsec : meromorphicSectionOfValue Y ⊤ (v + w) =
      meromorphicSectionOfValue Y ⊤ v + meromorphicSectionOfValue Y ⊤ w := by
    apply meromorphicSectionValue_injective Y ⊤
    rw [meromorphicSectionValue_ofValue, meromorphicSectionValue_add,
      meromorphicSectionValue_ofValue, meromorphicSectionValue_ofValue]
  unfold meromorphicGenericGerm
  rw [hsec, map_add]

set_option backward.isDefEq.respectTransparency false in
theorem meromorphicGenericGerm_smul
    (Y : Scheme.{u}) [IsIntegral Y] (r v : Y.functionField) :
    meromorphicGenericGerm Y (r * v) =
      r • meromorphicGenericGerm Y v := by
  obtain ⟨U, hηU, a, ha⟩ := Y.presheaf.exists_germ_eq r
  haveI : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
  rw [meromorphicGenericGerm_eq_germ Y U hηU,
    meromorphicGenericGerm_eq_germ Y U hηU]
  have hsec : meromorphicSectionOfValue Y U (r * v) =
      a • meromorphicSectionOfValue Y U v := by
    apply meromorphicSectionValue_injective Y U
    rw [meromorphicSectionValue_ofValue,
      meromorphicSectionValue_smul,
      meromorphicSectionValue_ofValue]
    change r * v = Y.germToFunctionField U a * v
    rw [show Y.germToFunctionField U a = r from ha]
  rw [hsec]
  have hsmul := PresheafOfModules.germ_smul
    (M := (meromorphicSheaf Y).val) (genericPoint Y) U hηU a
      (meromorphicSectionOfValue Y U v)
  change (meromorphicSheaf Y).presheaf.germ U (genericPoint Y) hηU
      (a • meromorphicSectionOfValue Y U v) =
    Y.presheaf.germ U (genericPoint Y) hηU a •
      (meromorphicSheaf Y).presheaf.germ U (genericPoint Y) hηU
        (meromorphicSectionOfValue Y U v) at hsmul
  rw [hsmul, ha]

def meromorphicGenericStalkLinearEquiv
    (Y : Scheme.{u}) [IsIntegral Y] :
    Y.functionField ≃ₗ[Y.functionField]
      (meromorphicSheaf Y).presheaf.stalk (genericPoint Y) :=
  LinearEquiv.ofBijective
    { toFun := meromorphicGenericGerm Y
      map_add' := meromorphicGenericGerm_add Y
      map_smul' := by
        intro r v
        exact meromorphicGenericGerm_smul Y r v }
    (meromorphicGenericGerm_bijective Y)

end Negativity
