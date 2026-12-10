module

public import MMP.AlgebraicGeometry.Bertini.GeneralHyperplane
import all MMP.AlgebraicGeometry.Bertini.GeneralHyperplane

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE

/-- Chevalley's dimension comparison for the closure of the actual image. -/
public theorem residualClosureImageDimension {k : Type u} [Field k] {U P : Scheme.{u}}
    [IrreducibleSpace U] (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [CompactSpace P]
    [QuasiSeparatedSpace P] (f : U ⟶ P) [QuasiCompact f] [LocallyOfFinitePresentation f] :
    topologicalKrullDim (closure (Set.range f)) ≤ topologicalKrullDim (Set.range f) :=
  MMP.Threefold.Bridges.topologicalKrullDim_closure_range_le_range p f

end FanoThreefolds.PanelE
