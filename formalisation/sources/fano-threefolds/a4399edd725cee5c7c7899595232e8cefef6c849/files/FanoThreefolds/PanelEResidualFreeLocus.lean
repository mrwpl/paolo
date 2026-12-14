import FanoThreefolds.PanelEResidualBertini
import StacksFrontier.Topology.Dimension.CoheightClosedSubset
import StacksFrontier.Topology.Dimension.DimensionLEOne

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open MMP.Threefold.Bridges (systemSection)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] globalSectionsModule recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- On an integral surface a system detecting codimension-one points misses only
finitely many closed points. The open is the union of the actual nonvanishing loci. -/
theorem residualFreeLocus_finite {S : Scheme.{u}} [IsNoetherian S] [IsIntegral S]
    (ds : topologicalKrullDim S = 2) (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M]
    (avoid : ∀ x : S, codimension (IrreducibleCloseds.closureSingleton x) < (2 : ℕ∞) →
      ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a) :
    let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S M a
    (U : Set S).Nonempty ∧ (U : Set S)ᶜ.Finite ∧ ∀ x : S, x ∉ U → IsClosed ({x} : Set S) := by
  classical
  intro U
  let Z := (U : Set S)ᶜ
  have closed : IsClosed Z := U.isOpen.isClosed_compl
  letI : QuasiSober Z := closed.isClosedEmbedding_subtypeVal.quasiSober
  have small : topologicalKrullDim Z ≤ 0 := by
    have bound := Stacks.Topology.topologicalKrullDim_le_of_le_coheight Z closed (d := 2) (j := 2) ds.le
    refine bound ?_
    intro x hx
    have ht : (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) := by
      by_contra! lt
      obtain ⟨a,ha⟩ := avoid x lt
      exact hx (Opens.mem_iSup.mpr ⟨a,ha⟩)
    rw [codimension_eq_coheight] at ht
    letI : PartialOrder S := specializationOrder S
    change (2 : ℕ∞) ≤ Order.coheight ((irreducibleSetEquivPoints (α := S)).symm x) at ht
    rwa [Order.coheight_orderIso] at ht
  have finite : Z.Finite := by
    have cover : (Subtype.val : Z → S) '' Set.univ = Z := by simp
    exact cover ▸ (Stacks.Topology.Dimension.finite_of_topologicalKrullDim_le_zero small).image Subtype.val
  refine ⟨?_,finite,fun x hx => ?_⟩
  · by_contra empty
    have all : Z = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x hx
      exact empty ⟨x,hx⟩
    let e := (Homeomorph.setCongr all).trans (Homeomorph.Set.univ S)
    have zero : topologicalKrullDim S ≤ 0 := e.isHomeomorph.topologicalKrullDim_eq.ge.trans small
    rw [ds] at zero
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 0) zero
  · have h := Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero small (⟨x,hx⟩ : Z)
    simpa only [Set.image_singleton] using closed.isClosedEmbedding_subtypeVal.isClosedMap _ h

/-- The original finite basis generates the restricted sheaf on the union of its
nonvanishing loci. The sections on the open come by restriction from the surface. -/
theorem residualBasis_generates_freeLocus {k : Type u} [Field k] {S : Scheme.{u}}
    [S.Over (Spec (.of k))] (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] {n : ℕ}
    (v : Fin (n+1) → Γ(M,⊤)) (onto : Function.Surjective (systemSection (k := k) v)) :
    let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S M a
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S ↘ Spec (.of k)⟩
    let L := (Scheme.Modules.pullback U.ι).obj M
    letI := isInvertible_pullbackObj U.ι M
    let b i := pullbackGlobalSections U.ι M (v i)
    ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤ := by
  intro U
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S ↘ Spec (.of k)⟩
  let L := (Scheme.Modules.pullback U.ι).obj M
  letI : Stacks.Ample.IsInvertibleModule U.toScheme L := isInvertible_pullbackObj U.ι M
  let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
  let r := Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.pullbackSectionsₗ k U.ι M
    (rfl : U.ι ≫ S ↘ Spec (.of k) = U.toScheme ↘ Spec (.of k))
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨a,ha⟩ := Opens.mem_iSup.mp y.2
  obtain ⟨c,rfl⟩ := onto a
  apply Opens.mem_iSup.mpr
  refine ⟨c,?_⟩
  have natural : systemSection b c = pullbackGlobalSections U.ι M (systemSection v c) := by
    change systemSection b c = r (systemSection v c)
    simp only [MMP.Threefold.Bridges.systemSection_apply,map_sum,map_smul] <;> rfl
  change y ∈ nonvanishingOpen _ L (systemSection b c)
  rw [natural,Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
  exact ha
end FanoThreefolds.PanelE
