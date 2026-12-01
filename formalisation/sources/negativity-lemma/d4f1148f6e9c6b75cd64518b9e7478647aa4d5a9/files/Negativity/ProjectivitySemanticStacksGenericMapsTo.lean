import Negativity.ProjectivitySemanticStacksStalkCoordinate
import Negativity.ProjectivitySemanticStacksLocalRank

/-! The generic comparison of a Stacks invertible sheaf with the associated
Cartier fractional-ideal sheaf preserves both codimension-one stalk lattices. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
  Stacks.AlgebraicGeometry.ReflexiveModules

namespace Negativity

universe u

attribute [local instance] isQuasicoherent_of_isInvertible

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.genericStacks_mapsTo_codimOne
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))))
    (z : Y) (hdim : ringKrullDim (Y.presheaf.stalk z) = 1) :
    Set.MapsTo (P.genericStacksLinearEquiv L s hs)
      (Set.range (P.associatedModuleSheaf.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ z))))
      (Set.range (L.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ z)))) := by
  classical
  have hz : Order.coheight z = 1 := by
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    exact_mod_cast hdim
  let Z : PrimeDivisor Y := PrimeDivisor.ofCoheightOne z hz
  have hZ : Z.genericPoint = z := PrimeDivisor.genericPoint_ofCoheightOne z hz
  rintro - ⟨n, rfl⟩
  obtain ⟨v, hv, hpoint⟩ := P.exists_stalk_rational_coordinate z n
  have hvreg : v * P.equation z ∈ stalkRegularSubring Y z :=
    (P.rational_in_stalk_lattice_iff z v).1 ⟨n, hpoint⟩
  have hvL' := (P.stacks_meromorphic_stalk_lattice_iff L s hs Z v).2
    (by simpa only [hZ] using hvreg)
  rw [hZ] at hvL'
  have hvL : ∃ m : L.presheaf.stalk z,
      L.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ z)) m =
          v • meromorphicGenericValue Y L s := by
    exact hvL'
  obtain ⟨m, hm⟩ := hvL
  refine ⟨m, ?_⟩
  change L.presheaf.stalkSpecializes
    ((genericPoint_spec Y).specializes (Set.mem_univ z)) m =
      (stacksRegularMeromorphicGenericBasis L s hs)
        (P.genericRationalLinearEquiv
          (P.associatedModuleSheaf.presheaf.stalkSpecializes
            ((genericPoint_spec Y).specializes (Set.mem_univ z)) n))
  rw [hv]
  exact hm

set_option backward.isDefEq.respectTransparency false in
theorem CartierPresentation.genericStacks_symm_mapsTo_codimOne
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (L : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible
      Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : MeromorphicSection Y.sheaf L)
    (hs : IsRegularMeromorphicSection Y.sheaf L s)
    (P : CartierPresentation (stacksWeilToQWeil
      (oldWeilToNew (weilDivisorOfMeromorphicSection Y L s hs))))
    (z : Y) (hdim : ringKrullDim (Y.presheaf.stalk z) = 1) :
    Set.MapsTo (P.genericStacksLinearEquiv L s hs).symm
      (Set.range (L.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ z))))
      (Set.range (P.associatedModuleSheaf.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ z)))) := by
  classical
  have hz : Order.coheight z = 1 := by
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    exact_mod_cast hdim
  let Z : PrimeDivisor Y := PrimeDivisor.ofCoheightOne z hz
  have hZ : Z.genericPoint = z := PrimeDivisor.genericPoint_ofCoheightOne z hz
  rintro - ⟨m, rfl⟩
  let v : Y.functionField :=
    (stacksRegularMeromorphicGenericBasis L s hs).symm
      (L.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ z)) m)
  have hv : L.presheaf.stalkSpecializes
      ((genericPoint_spec Y).specializes (Set.mem_univ z)) m =
        v • meromorphicGenericValue Y L s := by
    exact (stacksRegularMeromorphicGenericBasis L s hs).apply_symm_apply _ |>.symm
  have hL' : ∃ m' : L.presheaf.stalk Z.genericPoint,
      L.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ Z.genericPoint)) m' =
          v • meromorphicGenericValue Y L s := by
    rw [hZ]
    exact ⟨m, hv⟩
  have hP' := (P.stacks_meromorphic_associated_lattice_iff L s hs Z v).1 hL'
  rw [hZ] at hP'
  obtain ⟨n, hn⟩ := hP'
  obtain ⟨w, hw, hpoint⟩ := P.exists_stalk_rational_coordinate z n
  haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨z, Set.mem_univ _⟩⟩
  have hwv : w = v := meromorphicStalkGerm_injective Y z (hpoint.symm.trans hn)
  refine ⟨n, ?_⟩
  apply (P.genericStacksLinearEquiv L s hs).injective
  rw [LinearEquiv.apply_symm_apply]
  change (stacksRegularMeromorphicGenericBasis L s hs)
    (P.genericRationalLinearEquiv
      (P.associatedModuleSheaf.presheaf.stalkSpecializes
        ((genericPoint_spec Y).specializes (Set.mem_univ z)) n)) = _
  rw [hw, hwv]
  exact hv.symm

end Negativity
