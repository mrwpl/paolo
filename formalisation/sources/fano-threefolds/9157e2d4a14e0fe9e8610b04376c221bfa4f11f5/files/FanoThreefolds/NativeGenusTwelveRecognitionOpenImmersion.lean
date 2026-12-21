import FanoThreefolds.NativeGenusTwelveConstructionFibreIntegral
import FanoThreefolds.NativeGenusTwelveExistenceFamilyOpen
import FanoThreefolds.NativeGenusBoundLinearCurve

/-! A closed threefold contained in the smooth three-dimensional locus
is a connected component of that open subscheme. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus
  (goodOpen smoothOfRelativeDimension_goodOpen)
universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Chart

variable {k : Type u} [Field k] {Y Z : Scheme.{u}}

private theorem fills_component [IsIntegral Z] (i : Y ⟶ Z) [IsClosedImmersion i]
    (dy : topologicalKrullDim Y = 3) (dz : topologicalKrullDim Z ≤ 3) : IsIso i := by
  have all : Set.range i.base = Set.univ := by
    by_contra h
    have fin : topologicalKrullDim Z < ⊤ :=
      lt_of_le_of_lt dz (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 3))
    have lt := topologicalKrullDim_lt_of_isClosed_ne_univ i.isClosedEmbedding.isClosed_range h fin
    rw [topologicalKrullDim_range_eq i,dy] at lt
    exact (not_lt_of_ge dz) lt
  letI : Surjective i := ⟨Set.range_eq_univ.mp all⟩
  exact isIso_of_isClosedImmersion_of_surjective i

private theorem on_smooth_target [IsIntegral Y] (i : Y ⟶ Z) [IsClosedImmersion i]
    (t : Z ⟶ Spec (.of k)) [SmoothOfRelativeDimension 3 t]
    (dy : topologicalKrullDim Y = 3) : IsOpenImmersion i := by
  letI : Nonempty Z := ⟨i (genericPoint Y)⟩
  letI : Smooth t := SmoothOfRelativeDimension.smooth 3 t
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian t
  let z := i (genericPoint Y)
  let U : Z.Opens := ⟨connectedComponent z,
    Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian z⟩
  letI : ConnectedSpace U.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := z))
  letI : IsIntegral U.toScheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (U.ι ≫ t)
  have inc : Set.range i ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact (isPreconnected_range i.continuous).subset_connectedComponent
      (Set.mem_range_self (genericPoint Y))
  let f := IsOpenImmersion.lift U.ι i inc
  have fac : f ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (f ≫ U.ι) := by rw [fac]; infer_instance
  letI : IsClosedImmersion f := IsClosedImmersion.of_comp f U.ι
  have dz : topologicalKrullDim Z = 3 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 t
  letI : IsIso f := fills_component f dy
    (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dz.le)
  rw [← fac]
  infer_instance

theorem open_of_smooth_along [IsIntegral Y] (i : Y ⟶ Z) [IsClosedImmersion i]
    (t : Z ⟶ Spec (.of k)) [LocallyOfFinitePresentation t]
    (dy : topologicalKrullDim Y = 3) (inc : Set.range i ⊆ (goodOpen t 3 : Set Z)) :
    IsOpenImmersion i := by
  let U := goodOpen t 3
  have sub : Set.range i ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact inc
  let f := IsOpenImmersion.lift U.ι i sub
  have fac : f ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (f ≫ U.ι) := by rw [fac]; infer_instance
  letI : IsClosedImmersion f := IsClosedImmersion.of_comp f U.ι
  letI : SmoothOfRelativeDimension 3 (U.ι ≫ t) := smoothOfRelativeDimension_goodOpen t 3
  letI : IsOpenImmersion f := on_smooth_target f (U.ι ≫ t) dy
  rw [← fac]
  infer_instance

end FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
