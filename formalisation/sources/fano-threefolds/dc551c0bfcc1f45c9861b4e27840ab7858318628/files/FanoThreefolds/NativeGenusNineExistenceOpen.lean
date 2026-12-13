import FanoThreefolds.NativeGenusNineExistenceFibres
import FanoThreefolds.ClaudeGenusEightExistenceUnit06

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus
  (goodOpen smoothOfRelativeDimension_goodOpen avoidOpen mem_goodOpen mem_avoidOpen_iff
    smoothOfRelativeDimension_of_isPullback_avoid nonempty_of_isPullback_image)
universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

private abbrev smoothDomain (k : Type u) [Field k] :=
  goodOpen (project k) 3

private theorem smoothDomain_relative (k : Type u) [Field k] :
    SmoothOfRelativeDimension 3 ((smoothDomain k).ι ≫ project k) :=
  smoothOfRelativeDimension_goodOpen (project k) 3

private def smoothImage (k : Type u) [Field k] : (Space k).Opens := by
  letI := smoothDomain_relative k
  letI : Smooth ((smoothDomain k).ι ≫ project k) := SmoothOfRelativeDimension.smooth 3 _
  exact ⟨Set.range ((smoothDomain k).ι ≫ project k),
    ((smoothDomain k).ι ≫ project k).isOpenMap.isOpen_range⟩

/-- Points with independent equations whose fibres meet the relative smooth locus in
dimension three and avoid its complement. -/
def coefficientOpen (k : Type u) [Field k] : (Space k).Opens :=
  avoidOpen (project k) (smoothDomain k) ⊓ smoothImage k ⊓ independentOpen k

theorem mem_coefficientOpen_of_local (k : Type u) [Field k] {K : Type u} [Field K]
    [Algebra k K] (L : Fin 3 → Form K) (independent : LinearIndependent K L)
    (ne : Nonempty (sectionIdeal K L).subscheme)
    (localSmooth : ∀ x : (familyIdeal k).subscheme,
      project k x = coefficientPoint k L (IsLocalRing.closedPoint K) →
        ∃ V : (familyIdeal k).subscheme.Opens, x ∈ V ∧ SmoothOfRelativeDimension 3 (V.ι ≫ project k)) :
    coefficientPoint k L (IsLocalRing.closedPoint K) ∈ coefficientOpen k := by
  have above : ∀ x, project k x = coefficientPoint k L (IsLocalRing.closedPoint K) →
      x ∈ smoothDomain k := by
    intro x hx
    obtain ⟨V, hxV, hV⟩ := localSmooth x hx
    exact mem_goodOpen (project k) 3 hV hxV
  obtain ⟨w⟩ := ne
  obtain ⟨g, sq⟩ := fibre_cartesian k L
  have hit : project k (g w) = coefficientPoint k L (IsLocalRing.closedPoint K) := by
    have h := congrArg (fun m => m w) sq.w
    simp only [Scheme.Hom.comp_apply] at h
    exact h.trans (congrArg (coefficientPoint k L) (Subsingleton.elim _ _))
  refine ⟨⟨(mem_avoidOpen_iff (project k) (smoothDomain k) _).mpr above, ?_⟩,
    (coefficientPoint_mem_independentOpen k L).mpr independent⟩
  exact ⟨⟨g w, above (g w) hit⟩, hit⟩

/-- The section in primitive Plücker coordinates over every field-valued point
of the coefficient open is nonempty and smooth of dimension three. -/
theorem fibre_of_mem_coefficientOpen (k : Type u) [Field k] {K : Type u} [Field K]
    [Algebra k K] (L : Fin 3 → Form K)
    (h : coefficientPoint k L (IsLocalRing.closedPoint K) ∈ coefficientOpen k) :
    LinearIndependent K L ∧ Nonempty (sectionIdeal K L).subscheme ∧
      topologicalKrullDim (sectionIdeal K L).subscheme = 3 ∧
      SmoothOfRelativeDimension 3 ((sectionIdeal K L).subschemeι ≫ projToSpecCoeff K 13) := by
  obtain ⟨⟨avoid, ⟨y, hy⟩⟩, onMinor⟩ := h
  obtain ⟨g, sq⟩ := fibre_cartesian k L
  letI := smoothDomain_relative k
  haveI sm : SmoothOfRelativeDimension 3 ((sectionIdeal K L).subschemeι ≫ projToSpecCoeff K 13) :=
    smoothOfRelativeDimension_of_isPullback_avoid (project k) (smoothDomain k) 3
      (coefficientPoint k L) (fun p => by rw [Subsingleton.elim p (IsLocalRing.closedPoint K)]; exact avoid)
      g _ sq
  haveI ne : Nonempty (sectionIdeal K L).subscheme :=
    nonempty_of_isPullback_image (project k) (smoothDomain k) (coefficientPoint k L) g _ sq
      ⟨(smoothDomain k).ι y, y.2, hy⟩
  exact ⟨(coefficientPoint_mem_independentOpen k L).mp onMinor, ne,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3
      ((sectionIdeal K L).subschemeι ≫ projToSpecCoeff K 13), sm⟩

end
end FanoThreefolds.PanelE.GenusNine.Existence
