import Negativity.ProjectivitySemanticStacksGenericStalk

/-! The codimension-one lattice of an associated Cartier sheaf can be
read directly from its local rational equation. The statement works at
every point of the integral scheme. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
  Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.rational_in_stalk_lattice_iff
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (z : Y) (v : Y.functionField) :
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
    (∃ m : P.associatedModuleSheaf.presheaf.stalk z,
      stalkMapOfHom P.meromorphicSheafSubmodule.ι z m =
        (meromorphicSheaf Y).presheaf.germ ⊤ z (Set.mem_univ z)
          (meromorphicSectionOfValue Y ⊤ v)) ↔
      v * P.equation z ∈ stalkRegularSubring Y z := by
  classical
  letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, Set.mem_univ _⟩⟩
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨U, hzU, p, rfl⟩ :=
      P.associatedModuleSheaf.presheaf.exists_germ_eq m
    have hmap := stalkMapOfHom_germ P.meromorphicSheafSubmodule.ι z U hzU p
    have hm' : (meromorphicSheaf Y).presheaf.germ U z hzU
        (Scheme.Modules.Hom.app P.meromorphicSheafSubmodule.ι U p) =
      (meromorphicSheaf Y).presheaf.germ ⊤ z (Set.mem_univ z)
        (meromorphicSectionOfValue Y ⊤ v) := by
      exact hmap.symm.trans hm
    obtain ⟨W, hzW, iU, iTop, heq⟩ :=
      (meromorphicSheaf Y).presheaf.germ_eq z hzU (Set.mem_univ z) _ _ hm'
    haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
    haveI : Nonempty W := ⟨⟨z, hzW⟩⟩
    haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ z⟩⟩
    have hval : meromorphicSectionValue Y U
        (Scheme.Modules.Hom.app P.meromorphicSheafSubmodule.ι U p) = v := by
      have heqval := congrArg (meromorphicSectionValue Y W) heq
      rw [meromorphicSectionValue_restrict,
        meromorphicSectionValue_restrict,
        meromorphicSectionValue_ofValue] at heqval
      exact heqval
    have hp : (Scheme.Modules.Hom.app P.meromorphicSheafSubmodule.ι U p) ∈
        P.meromorphicSectionsSubmodule U := by
      have happ : Scheme.Modules.Hom.app P.meromorphicSheafSubmodule.ι U p = p.1 := rfl
      rw [happ]
      have hp' := p.property
      change (p.1 : Γ(meromorphicSheaf Y, U)) ∈
        (if h : Nonempty U then P.meromorphicSectionsSubmodule U else ⊤) at hp'
      simpa only [dite_eq_left (inferInstance : Nonempty U)] using hp'
    have := hp z hzU
    change meromorphicSectionValue Y U
      (Scheme.Modules.Hom.app P.meromorphicSheafSubmodule.ι U p) *
        P.equation z ∈ stalkRegularSubring Y z at this
    rwa [hval] at this
  · intro hv
    obtain ⟨V, hV, hzV, a, ha⟩ :=
      exists_local_regular_representative Y hv (P.chart z) (P.mem_chart z)
    haveI : Nonempty V := ⟨⟨z, hzV⟩⟩
    haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ z⟩⟩
    have hmem : meromorphicSectionOfValue Y V v ∈
        P.meromorphicSectionsSubmodule V := by
      intro w hw
      change meromorphicSectionValue Y V (meromorphicSectionOfValue Y V v) *
        P.equation w ∈ stalkRegularSubring Y w
      rw [meromorphicSectionValue_ofValue]
      apply (P.regular_mul_equation_iff w z (hV hw) v).2
      refine ⟨Y.presheaf.germ V w hw a, ?_⟩
      rw [Y.algebraMap_germ_eq_germToFunctionField hw]
      exact ha
    have hmem' : meromorphicSectionOfValue Y V v ∈
        P.meromorphicSheafSubmodule.obj (Opposite.op V) := by
      change meromorphicSectionOfValue Y V v ∈
        (if h : Nonempty V then P.meromorphicSectionsSubmodule V else ⊤)
      simpa only [dite_eq_left (inferInstance : Nonempty V)] using hmem
    let p : Γ(P.associatedModuleSheaf, V) :=
      ⟨meromorphicSectionOfValue Y V v, hmem'⟩
    refine ⟨P.associatedModuleSheaf.presheaf.germ V z hzV p, ?_⟩
    have hmap := stalkMapOfHom_germ P.meromorphicSheafSubmodule.ι z V hzV p
    change (stalkMapOfHom P.meromorphicSheafSubmodule.ι z)
      (TopCat.Presheaf.germ (C := Ab.{u})
        P.meromorphicSheafSubmodule.toSheafOfModules.val.presheaf V z hzV p) = _
    rw [hmap]
    change (meromorphicSheaf Y).presheaf.germ V z hzV
      (meromorphicSectionOfValue Y V v) = _
    rw [← (meromorphicSheaf Y).presheaf.germ_res_apply
      (homOfLE le_top) z hzV (meromorphicSectionOfValue Y ⊤ v)]
    congr 1

end Negativity
