import Negativity.ProjectivitySemanticStacksGenericLattice
import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.StalkCriterion

/-! The fractional-ideal sheaf has the full meromorphic-function stalk at the
generic point. This is the canonical inclusion, with no choice of basis. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
  Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

theorem CartierPresentation.generic_inclusion_stalk_surjective
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    Function.Surjective (stalkMapOfHom P.meromorphicSheafSubmodule.ι
      (genericPoint Y)) := by
  classical
  intro t
  obtain ⟨U, hηU, s, rfl⟩ :=
    (meromorphicSheaf Y).presheaf.exists_germ_eq t
  haveI : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
  let v := meromorphicSectionValue Y U s
  obtain ⟨V, hVU, hηV, hm⟩ :=
    P.exists_generic_local_section_of_rational_below U hηU v
  haveI : Nonempty V := ⟨⟨genericPoint Y, hηV⟩⟩
  have hm' : meromorphicSectionOfValue Y V v ∈
      P.meromorphicSheafSubmodule.obj (Opposite.op V) := by
    change meromorphicSectionOfValue Y V v ∈
      (if h : Nonempty V then P.meromorphicSectionsSubmodule V else ⊤)
    simpa only [dite_eq_left (inferInstance : Nonempty V)] using hm
  let p : Γ(P.associatedModuleSheaf, V) :=
    ⟨meromorphicSectionOfValue Y V v, hm'⟩
  refine ⟨P.associatedModuleSheaf.presheaf.germ V (genericPoint Y) hηV p, ?_⟩
  have hmap := stalkMapOfHom_germ P.meromorphicSheafSubmodule.ι
    (genericPoint Y) V hηV p
  change (stalkMapOfHom P.meromorphicSheafSubmodule.ι (genericPoint Y))
    (TopCat.Presheaf.germ (C := Ab.{u})
      P.meromorphicSheafSubmodule.toSheafOfModules.val.presheaf V
      (genericPoint Y) hηV p) = _
  rw [hmap]
  change (meromorphicSheaf Y).presheaf.germ V (genericPoint Y) hηV
    (meromorphicSectionOfValue Y V v) =
    (meromorphicSheaf Y).presheaf.germ U (genericPoint Y) hηU s
  rw [← (meromorphicSheaf Y).presheaf.germ_res_apply
    (homOfLE hVU) (genericPoint Y) hηV s]
  congr 1
  apply meromorphicSectionValue_injective Y V
  rw [meromorphicSectionValue_ofValue,
    meromorphicSectionValue_restrict]

theorem CartierPresentation.generic_inclusion_stalk_bijective
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D) :
    Function.Bijective (stalkMapOfHom P.meromorphicSheafSubmodule.ι
      (genericPoint Y)) := by
  refine ⟨?_, P.generic_inclusion_stalk_surjective⟩
  have hinj (U : Y.Opens) : Function.Injective
      (((Scheme.Modules.toPresheaf Y).map P.meromorphicSheafSubmodule.ι).app
        (Opposite.op U)) := by
    intro a b hab
    exact Subtype.ext hab
  change Function.Injective ((TopCat.Presheaf.stalkFunctor Ab.{u}
    (genericPoint Y)).map
      ((Scheme.Modules.toPresheaf Y).map P.meromorphicSheafSubmodule.ι))
  exact TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective hinj
    (genericPoint Y)

end Negativity
