import Negativity.CartierPresheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks

/-! Rational functions regular in every stalk glue to regular sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat.Presheaf

namespace Negativity

universe u

theorem exists_section_of_stalkRegular
    (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (h : Y.functionField)
    (hh : ∀ x : Y, x ∈ U → h ∈ stalkRegularSubring Y x) :
    ∃ a : Γ(Y, U), Y.germToFunctionField U a = h := by
  classical
  choose V hVU hxV a ha using
    (fun x : U => exists_local_regular_representative Y (hh x.1 x.2) U x.2)
  have hcover : (⨆ x : U, V x) = U := by
    apply le_antisymm
    · exact iSup_le hVU
    · intro x hx
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf V a := by
    intro i j
    apply TopCat.Presheaf.section_ext Y.sheaf (V i ⊓ V j)
    intro x hx
    apply (IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField)
    have hxi : x ∈ V i := (Opens.mem_inf.mp hx).1
    have hxj : x ∈ V j := (Opens.mem_inf.mp hx).2
    haveI : Nonempty (V i) := ⟨⟨x, hxi⟩⟩
    haveI : Nonempty (V j) := ⟨⟨x, hxj⟩⟩
    erw [Y.presheaf.germ_res_apply (Opens.infLELeft (V i) (V j)) x hx (a i),
      Y.presheaf.germ_res_apply (Opens.infLERight (V i) (V j)) x hx (a j)]
    rw [Y.algebraMap_germ_eq_germToFunctionField hxi,
      Y.algebraMap_germ_eq_germToFunctionField hxj]
    exact (ha i).trans (ha j).symm
  have hsheaf : Y.presheaf.IsSheaf := Y.sheaf.property
  obtain ⟨b, hb, _⟩ := hsheaf.isSheafUniqueGluing V a hcompat
  let bU : Γ(Y, U) := Y.presheaf.map (eqToHom hcover.symm).op b
  refine ⟨bU, ?_⟩
  let i : U := Classical.choice (inferInstance : Nonempty U)
  letI : Nonempty (V i) := ⟨⟨i.1, hxV i⟩⟩
  have hres : Y.presheaf.map (homOfLE (hVU i)).op bU = a i := by
    dsimp only [bU]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    have heq : (eqToHom hcover.symm).op ≫ (homOfLE (hVU i)).op =
        (Opens.leSupr V i).op := Subsingleton.elim _ _
    rw [heq]
    exact hb i
  have hval : Y.germToFunctionField (V i)
      (Y.presheaf.map (homOfLE (hVU i)).op bU) =
      Y.germToFunctionField U bU := by
    rw [← Y.presheaf.germ_res_apply (homOfLE (hVU i))
      (genericPoint Y) (((genericPoint_spec Y).mem_open_set_iff (V i).isOpen).mpr
        (by simpa using (inferInstance : Nonempty (V i)))) bU]
  rw [← hval, hres]
  exact ha i

/-- The regular section representing an everywhere-regular rational function
is unique on a nonempty open of an integral scheme. -/
theorem existsUnique_section_of_stalkRegular
    (Y : Scheme.{u}) [IsIntegral Y]
    (U : Y.Opens) [Nonempty U] (h : Y.functionField)
    (hh : ∀ x : Y, x ∈ U → h ∈ stalkRegularSubring Y x) :
    ∃! a : Γ(Y, U), Y.germToFunctionField U a = h := by
  obtain ⟨a, ha⟩ := exists_section_of_stalkRegular Y U h hh
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact Y.germToFunctionField_injective U (hb.trans ha.symm)

end Negativity
