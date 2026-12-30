import RationalCurves.FibreDivision

/-! Sectionwise kernel test for the actual twisted fibre ideal, written
with the pullback of the kernel of the residue-field point. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4100

theorem fibre_kernel_expanded {K : Type u} [Field K] (C : SmoothProjectiveCurve K)
    {Y : Scheme.{u}} [IsIntegral Y] (p : Y ⟶ C.carrier) [Surjective p]
    (M : Y.Modules) [M.IsLineBundle] (c : C.carrier) (hc : IsClosed ({c} : Set C.carrier))
    {U : C.carrier.Opens} {v : Γ((C.carrier.fromSpecResidueField c).ker.toModules,U)}
    (hf : IsFrame _ U v) :
    let φ : moduleTensor M ((Scheme.Modules.pullback p).obj
        (C.carrier.fromSpecResidueField c).ker.toModules) ⟶ M :=
      tensorMap (𝟙 M) ((Scheme.Modules.pullback p).map (Point.incl c) ≫
        (pullbackUnitIso p).hom) ≫ (tensorUnitIso M).hom
    Mono φ ∧ ∀ s : Γ(M,p ⁻¹ᵁ U), (cokernel.π φ).app (p ⁻¹ᵁ U) s = 0 →
      ∃ t : Γ(M,p ⁻¹ᵁ U), p.app U ((Point.incl c).app U v) • t = s := by
  letI := Point.invertible C c hc
  letI hi := Fibre.injective p c M hc (Point.proper_point C c hc)
  exact ⟨hi, Fibre.divide_kernel p c M hf⟩

#check fibre_kernel_expanded
#check Fibre.divide_kernel
#print axioms fibre_kernel_expanded
#print axioms Fibre.tensor_res
#print axioms Fibre.tensor_bij
#print axioms Fibre.divide
#print axioms Fibre.J
#print axioms Fibre.equation
#print axioms Fibre.eval
#print axioms Fibre.mult
#print axioms Fibre.pure
#print axioms Fibre.pulled
#print axioms Fibre.test
#print axioms Fibre.off_surj
#print axioms Fibre.injective
#print axioms Fibre.quotient
#print axioms Fibre.restrict
#print axioms Fibre.restrict_mult
#print axioms Fibre.off_zero
#print axioms Fibre.sequence
#print axioms Fibre.divide_kernel
end
end RationalCurves
