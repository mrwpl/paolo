import RationalCurves.SaturationMap
import RationalCurves.DirectedSheafDeterminant
import MiyaokaMori.AlgebraicGeometry.Modules.ExteriorPower.ExteriorPowerPullbackIso
import MiyaokaMori.AlgebraicGeometry.Varieties.Smooth.Stacks056s
import MiyaokaMori.RingTheory.RegularLocalRing.RegularLocalRingUfd

/-! The saturated exterior image is a line bundle on the ambient
smooth variety. The map from the top exterior power becomes
invertible on the whole regular locus. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Pfaffian
universe u
namespace RationalCurves.Reflexive
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X : Scheme.{u}} {D L : X.Modules}

theorem iso_on (U : X.Opens) (f : D ⟶ L)
    (h : ∀ x ∈ U, Function.Bijective (moduleStalkMap X x f)) :
    IsIso ((Scheme.Modules.pullback U.ι).map f) := by
  have : IsIso ((restrictFunctor U.ι).map f) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective
      ((SheafOfModules.toSheaf X.ringCatSheaf).map f) (U.ι ''ᵁ V)
      (fun x hx => h x (U.ι_image_le V hx))
  let e := restrictFunctorIsoPullback U.ι
  have h' : (Scheme.Modules.pullback U.ι).map f =
      e.inv.app D ≫ (restrictFunctor U.ι).map f ≫ e.hom.app L := by
    rw [e.hom.naturality,← Category.assoc,e.inv_hom_id_app,Category.id_comp]
  rw [h']
  infer_instance

variable [IsIntegral X] {T V : X.Modules} (i : V ⟶ dualSheaf T) (r : ℕ)

def determinant : X.Modules := saturation (moduleExteriorMap X r i)
def canonical : moduleExteriorPower X V r ⟶ determinant i r := factor (moduleExteriorMap X r i)

variable [V.IsCoherent] [T.IsLocallyFree] [T.IsFiniteType]
  {x : X} (hx : x ∈ regular i)

include hx in
theorem determinant_line [IsLocallyNoetherian X]
    (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    (determinant i (rankAtStalk V x)).IsLineBundle := by
  let r := rankAtStalk V x
  let E := dualSheaf T
  have : E.IsLocallyFree := isLocallyFree_of_iso (dualSheafIsoOld T).symm (isLocallyFree_dual' T)
  have : E.IsFiniteType :=
    isFiniteType_of_iso (dualSheafIsoOld T).symm (isFiniteType_dual T inferInstance)
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  have : V.IsFiniteType := IsCoherent.finiteType
  have hg : genericPoint X ∈ regular i := ((genericPoint_spec X).mem_open_set_iff (regular i).2).mpr
    ⟨x,trivial,hx⟩
  have hgr : genericPoint X ∈ splitOpen i r := by
    obtain ⟨n,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    unfold r
    rw [stalk_on_split ha,← regular_eq ha]
    exact hg
  obtain ⟨hl,hf,_⟩ := exteriorPower_isLocallyFree E (rankAtStalk E x) r
    inferInstance inferInstance (fun y => rankAtStalk_eq_of_connected E y x)
  have : (moduleExteriorPower X E r).IsLocallyFree := hl
  have : (moduleExteriorPower X E r).IsFiniteType := hf
  exact Primitive.invertible _ _ fac (rank_image i hgr)

include hx in
theorem canonical_regular [(determinant i (rankAtStalk V x)).IsLineBundle] :
    IsIso ((Scheme.Modules.pullback (regular i).ι).map (canonical i (rankAtStalk V x))) := by
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  have : V.IsFiniteType := IsCoherent.finiteType
  have : (saturation (moduleExteriorMap X (rankAtStalk V x) i)).IsLineBundle :=
    (inferInstance : (determinant i (rankAtStalk V x)).IsLineBundle)
  apply iso_on
  intro y hy
  have hyr : y ∈ splitOpen i (rankAtStalk V x) := by
    obtain ⟨n,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    rw [stalk_on_split ha,← regular_eq ha]
    exact hy
  exact factor_at _ y (split_rank i hyr)

end
end RationalCurves.Reflexive
