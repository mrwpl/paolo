import Negativity.ProjectivitySemanticStacksGenericEquiv

/-! A germ of the Cartier fractional-ideal sheaf has one rational value,
independently of whether it is read at the point or in the generic stalk. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
  Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

theorem meromorphicStalkGerm_eq_germ
    (Y : Scheme.{u}) [IsIntegral Y]
    (z : Y) (U : Y.Opens) (hzU : z ∈ U) (v : Y.functionField) :
    letI : Nonempty U := ⟨⟨z, hzU⟩⟩
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ _⟩⟩
    (meromorphicSheaf Y).presheaf.germ ⊤ z (Set.mem_univ z)
      (meromorphicSectionOfValue Y ⊤ v) =
      (meromorphicSheaf Y).presheaf.germ U z hzU
        (meromorphicSectionOfValue Y U v) := by
  letI : Nonempty U := ⟨⟨z, hzU⟩⟩
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ _⟩⟩
  rw [← (meromorphicSheaf Y).presheaf.germ_res_apply
    (homOfLE le_top) z hzU (meromorphicSectionOfValue Y ⊤ v)]
  congr 1

theorem meromorphicStalkGerm_injective
    (Y : Scheme.{u}) [IsIntegral Y] (z : Y) :
    Function.Injective (fun v : Y.functionField =>
      letI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ _⟩⟩
      (meromorphicSheaf Y).presheaf.germ ⊤ z (Set.mem_univ z)
        (meromorphicSectionOfValue Y ⊤ v)) := by
  intro v w hvw
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ _⟩⟩
  obtain ⟨U, hzU, iV, iW, heq⟩ :=
    (meromorphicSheaf Y).presheaf.germ_eq z (Set.mem_univ z)
      (Set.mem_univ z) _ _ hvw
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  have heqval := congrArg (meromorphicSectionValue Y U) heq
  rw [meromorphicSectionValue_restrict, meromorphicSectionValue_restrict,
    meromorphicSectionValue_ofValue, meromorphicSectionValue_ofValue] at heqval
  exact heqval

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.exists_stalk_rational_coordinate
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (z : Y) (n : P.associatedModuleSheaf.presheaf.stalk z) :
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ _⟩⟩
    ∃ v : Y.functionField,
      P.genericRationalLinearEquiv
        (P.associatedModuleSheaf.presheaf.stalkSpecializes
          ((genericPoint_spec Y).specializes (Set.mem_univ z)) n) = v ∧
      stalkMapOfHom P.meromorphicSheafSubmodule.ι z n =
        (meromorphicSheaf Y).presheaf.germ ⊤ z (Set.mem_univ z)
          (meromorphicSectionOfValue Y ⊤ v) := by
  classical
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ _⟩⟩
  obtain ⟨U, hzU, p, rfl⟩ := P.associatedModuleSheaf.presheaf.exists_germ_eq n
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  have hηU : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr ⟨z, trivial, hzU⟩
  let q : Γ(meromorphicSheaf Y, U) :=
    Scheme.Modules.Hom.app P.meromorphicSheafSubmodule.ι U p
  let v : Y.functionField := meromorphicSectionValue Y U q
  have hq : q = meromorphicSectionOfValue Y U v := by
    apply meromorphicSectionValue_injective Y U
    exact (meromorphicSectionValue_ofValue Y U v).symm
  refine ⟨v, ?_, ?_⟩
  · rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
    have hval : P.genericMeromorphicLinearEquiv
        (P.associatedModuleSheaf.presheaf.germ U (genericPoint Y) hηU p) =
        meromorphicGenericGerm Y v := by
      change stalkLinearMap P.associatedModuleSheaf (meromorphicSheaf Y)
        P.meromorphicSheafSubmodule.ι (genericPoint Y)
          (P.associatedModuleSheaf.presheaf.germ U (genericPoint Y) hηU p) = _
      rw [stalkLinearMap_germ]
      change (meromorphicSheaf Y).presheaf.germ U (genericPoint Y) hηU q = _
      rw [hq]
      exact (meromorphicGenericGerm_eq_germ Y U hηU v).symm
    change (meromorphicGenericStalkLinearEquiv Y).symm
      (P.genericMeromorphicLinearEquiv
        (P.associatedModuleSheaf.presheaf.germ U (genericPoint Y) hηU p)) = v
    rw [hval]
    exact (meromorphicGenericStalkLinearEquiv Y).symm_apply_apply v
  · have hmap := stalkMapOfHom_germ P.meromorphicSheafSubmodule.ι z U hzU p
    change (stalkMapOfHom P.meromorphicSheafSubmodule.ι z)
      (TopCat.Presheaf.germ (C := Ab.{u})
        P.meromorphicSheafSubmodule.toSheafOfModules.val.presheaf U z hzU p) = _
    rw [hmap]
    change (meromorphicSheaf Y).presheaf.germ U z hzU q = _
    rw [hq]
    exact (meromorphicStalkGerm_eq_germ Y z U hzU v).symm

end Negativity
