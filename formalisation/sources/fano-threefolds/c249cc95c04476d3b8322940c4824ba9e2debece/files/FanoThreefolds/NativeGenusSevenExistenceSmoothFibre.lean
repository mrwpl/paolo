import FanoThreefolds.NativeGenusSevenExistenceRegularChartOpen

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
noncomputable section

variable (k : Type u) [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem exists_family_chart (x : (familyIdeal k).subscheme) :
    ∃ m : Fin 16, x ∈ subschemeChart (familyIdeal k).subschemeι m := by
  have cover := (relativeChart_cover k).ge (show x ∈ ⊤ from trivial)
  exact Opens.mem_iSup.mp cover

/-- Every point above the same regular original-field tuple of seven linear forms has a neighbourhood in the
universal family smooth of relative dimension three. -/
theorem smooth_near_regular_tuple [IsAlgClosed k] (L : Fin 7 → Form k) (reg : Flag.regularRows L)
    (x : (familyIdeal k).subscheme) (atL : project k x = coefficientPoint k L (IsLocalRing.closedPoint k)) :
    ∃ V : (familyIdeal k).subscheme.Opens, x ∈ V ∧ SmoothOfRelativeDimension 3 (V.ι ≫ project k) := by
  obtain ⟨m, hx⟩ := exists_family_chart k x
  obtain ⟨e, inside⟩ := regular_tuple_hits_chart_minor k L reg m x hx atL
  exact ⟨minorOpen k m e, inside, smooth_minorOpen k m e⟩

end
end FanoThreefolds.PanelE.GenusSeven.Existence
