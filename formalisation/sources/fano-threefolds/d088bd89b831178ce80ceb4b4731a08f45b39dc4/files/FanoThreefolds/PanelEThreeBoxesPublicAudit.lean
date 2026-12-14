import FanoThreefolds

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace Stacks.Duality
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso tensorPowModuleOneIso)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open MMP.Threefold.Bridges (systemSection)

universe u
namespace FanoThreefolds.PanelE.ThreeBoxesAudit
attribute [local instance] recognitionDivisorInvertible globalSectionsModule ModuleCat.hasDerivedCategory
  _root_.SheafOfModules.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
@[instance_reducible] noncomputable local instance (Y : Scheme.{u}) : MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


example : ∀ {S : Scheme.{u}} [IsNoetherian S] [IsIntegral S]
    (ds : topologicalKrullDim S = 2) (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M]
    (avoid : ∀ x : S, codimension (IrreducibleCloseds.closureSingleton x) < (2 : ℕ∞) →
      ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a),
    let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S M a
    (U : Set S).Nonempty ∧ (U : Set S)ᶜ.Finite ∧ ∀ x : S, x ∉ U → IsClosed ({x} : Set S) :=
  @FanoThreefolds.PanelE.residualFreeLocus_finite.{u}

#print axioms FanoThreefolds.PanelE.residualFreeLocus_finite

example : ∀ {k : Type u} [Field k] {S : Scheme.{u}}
    [S.Over (Spec (.of k))] (M : S.Modules) [Stacks.Ample.IsInvertibleModule S M] {n : ℕ}
    (v : Fin (n+1) → Γ(M,⊤)) (onto : Function.Surjective (systemSection (k := k) v)),
    let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S M a
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S ↘ Spec (.of k)⟩
    let L := (Scheme.Modules.pullback U.ι).obj M
    letI := isInvertible_pullbackObj U.ι M
    let b i := pullbackGlobalSections U.ι M (v i)
    ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤ :=
  @FanoThreefolds.PanelE.residualBasis_generates_freeLocus.{u}

#print axioms FanoThreefolds.PanelE.residualBasis_generates_freeLocus

example : ∀ {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3),
    let A := Stacks.SheafOfModules.dualSheaf X.presheaf X.ringCatIsSheaf (Scheme.Hom.relativeDifferentialForms s 3)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → (Module.rank ℝ (MMP.Mori.OneCycle ℝ s ⧸ MMP.Mori.OneCycle.numericallyTrivial s)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) →
    ∀ (t : A.sections), t.eval (op ⊤) ≠ 0 →
    let S := zeroScheme X A (t.eval (op ⊤))
    letI : S.subscheme.Over (Spec (.of k)) := ⟨S.subschemeι ≫ s⟩
    let G := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    IsRegular S.subscheme →
    ∃ (B : S.subscheme.IdealSheafData) (_ : Stacks.Divisors.IsEffectiveCartierDivisor B)
      (M : S.subscheme.Modules) (inv : Stacks.Ample.IsInvertibleModule S.subscheme M),
      letI := inv
      ∃ (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G), fixedCompleteBaseIdeal G ≤ B ∧
        Function.Bijective ((fixedResidualMultiply M B ≫ e.hom).app ⊤) ∧
        ∃ (n : ℕ) (_ : 2 ≤ n) (v : Module.Basis (Fin (n+1)) k Γ(M,⊤)),
          let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S.subscheme M a
          letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S.subschemeι ≫ s⟩
          let L := (Scheme.Modules.pullback U.ι).obj M
          letI := isInvertible_pullbackObj U.ι M
          let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
          (U : Set S.subscheme).Nonempty ∧ (U : Set S.subscheme)ᶜ.Finite ∧
          (∀ x : S.subscheme, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x)) ∧
          ∃ free : ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤,
            topologicalKrullDim (Set.range
              (morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free)) < 2 :=
  @FanoThreefolds.PanelE.anticanonicalFailure_residualImage_lt_two.{u}

#print axioms FanoThreefolds.PanelE.anticanonicalFailure_residualImage_lt_two

end FanoThreefolds.PanelE.ThreeBoxesAudit

-- Genus-four public conclusions.
namespace FanoThreefolds.PanelE.GenusFour

#check @modelStatement_proved.{u}
#check @Family.locusStatement_proved.{u}

example : ModelStatement.{u} := modelStatement_proved
example : ExpandedModelStatement.{u} := modelStatement_proved
example : Family.LocusStatement.{u} := Family.locusStatement_proved
example : Family.ExpandedLocusStatement.{u} := Family.locusStatement_proved

end FanoThreefolds.PanelE.GenusFour
#print axioms FanoThreefolds.PanelE.GenusFour.quadric_ne_zero
#print axioms FanoThreefolds.PanelE.GenusFour.cubicCut_regular
#print axioms FanoThreefolds.PanelE.GenusFour.cubicCut_cartier
#print axioms FanoThreefolds.PanelE.GenusFour.iteratedPresentation
#print axioms FanoThreefolds.PanelE.GenusFour.modelSections
#print axioms FanoThreefolds.PanelE.GenusFour.modelSectionRanks
#print axioms FanoThreefolds.PanelE.GenusFour.modelGeometry
#print axioms FanoThreefolds.PanelE.GenusFour.modelCanonicalCube
#print axioms FanoThreefolds.PanelE.GenusFour.cubicTwistAmple
#print axioms FanoThreefolds.PanelE.GenusFour.cubicDivisorAmple
#print axioms FanoThreefolds.PanelE.GenusFour.cubicNeighbourhoodComplement
#print axioms FanoThreefolds.PanelE.GenusFour.cubicCutPicard
#print axioms FanoThreefolds.PanelE.GenusFour.modelPicardRestriction
#print axioms FanoThreefolds.PanelE.GenusFour.modelStatement_proved
#print axioms FanoThreefolds.PanelE.GenusFour.Family.coefficient_counts
#print axioms FanoThreefolds.PanelE.GenusFour.Family.specialize_forms
#print axioms FanoThreefolds.PanelE.GenusFour.Family.comap_ringEquationIdeal
#print axioms FanoThreefolds.PanelE.GenusFour.Family.fiberComparison_proved
#print axioms FanoThreefolds.PanelE.GenusFour.example_homogeneous_minor
#print axioms FanoThreefolds.PanelE.GenusFour.affine_minor_of_euler
#print axioms FanoThreefolds.PanelE.GenusFour.example_affine_minor
#print axioms FanoThreefolds.PanelE.GenusFour.regularPair_of_relPrime
#print axioms FanoThreefolds.PanelE.GenusFour.example_regular
#print axioms FanoThreefolds.PanelE.GenusFour.Family.pair_chartKernel
#print axioms FanoThreefolds.PanelE.GenusFour.Family.pair_smooth_of_chart_quotients
#print axioms FanoThreefolds.PanelE.GenusFour.exampleQuadric_val
#print axioms FanoThreefolds.PanelE.GenusFour.exampleCubic_val
#print axioms FanoThreefolds.PanelE.GenusFour.example_smooth
#print axioms FanoThreefolds.PanelE.GenusFour.regularPair_of_regularCoefficient_ne_zero
#print axioms FanoThreefolds.PanelE.GenusFour.linePolynomial_map
#print axioms FanoThreefolds.PanelE.GenusFour.regularCoefficient_map
#print axioms FanoThreefolds.PanelE.GenusFour.example_regularCoefficient
#print axioms FanoThreefolds.PanelE.GenusFour.Family.relativeAmbientSquare
#print axioms FanoThreefolds.PanelE.GenusFour.Family.squareOfComap
#print axioms FanoThreefolds.PanelE.GenusFour.Family.relativeCuts
#print axioms FanoThreefolds.PanelE.GenusFour.Family.pairProjection_proper
#print axioms FanoThreefolds.PanelE.GenusFour.Family.pairProjection_lfp
#print axioms FanoThreefolds.PanelE.GenusFour.Family.pairBaseChange
#print axioms FanoThreefolds.PanelE.GenusFour.Family.flat_relativeDimension_of_regularCoefficient_unit
#print axioms FanoThreefolds.PanelE.GenusFour.Family.smoothDimension_good
#print axioms FanoThreefolds.PanelE.GenusFour.Family.chartUnit
#print axioms FanoThreefolds.PanelE.GenusFour.Family.goodOpen_relativeSmooth
#print axioms FanoThreefolds.PanelE.GenusFour.Family.specialized_denominator
#print axioms FanoThreefolds.PanelE.GenusFour.Family.point_mem_iff
#print axioms FanoThreefolds.PanelE.GenusFour.Family.locusStatement_proved
