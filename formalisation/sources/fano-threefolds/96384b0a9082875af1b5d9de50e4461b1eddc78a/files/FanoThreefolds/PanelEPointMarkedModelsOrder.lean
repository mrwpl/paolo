import FanoThreefolds.PanelEPointMarkedStalkDescent

noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra chartAlgebra

/-- Move the marked chart from one coefficient extension to another through a rational
point of the original model. The same marked point on the second extension works for every
power of its maximal ideal, and its evaluation extends the displayed original evaluation. -/
theorem exists_mark_between_coefficient_extensions
    {E : Type u} [Field E] {n m : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading E n (d l))
    (K : Type v) [Field K] [Algebra E K] (L : Type w) [Field L] [Algebra E L]
    (i : Fin (n+1)) (v₀ : Fin n → E) :
    let G := extendForms d F (algebraMap E K)
    let H := extendForms d F (algebraMap E L)
    ∀ [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (canonicalBundle (atlasStructure d F))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (atlasAnticanonical d F)]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (canonicalBundle (atlasStructure d G))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (atlasAnticanonical d G)]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d H) (canonicalBundle (atlasStructure d H))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d H) (atlasAnticanonical d H)]
      (x : atlasScheme d G) (hx : x ∈ atlasOpen d G i) (a : chartSections d G i →ₐ[K] K),
      RingHom.ker a = ((isAffineOpen_subschemeChart (atlasInclusion d G) i).primeIdealOf ⟨x,hx⟩).asIdeal →
      (∀ p, a (sourcePresentation d G i p) = MvPolynomial.aeval ((algebraMap E K) ∘ v₀) p) →
      ∃ (y : atlasScheme d H) (hy : y ∈ atlasOpen d H i) (b : chartSections d H i →ₐ[L] L),
        IsClosed ({y} : Set (atlasScheme d H)) ∧
        RingHom.ker b = ((isAffineOpen_subschemeChart (atlasInclusion d H) i).primeIdealOf ⟨y,hy⟩).asIdeal ∧
        (∃ (z : atlasScheme d F) (hz : z ∈ atlasOpen d F i) (a₀ : chartSections d F i →ₐ[E] E),
          IsClosed ({z} : Set (atlasScheme d F)) ∧
          RingHom.ker a₀ = ((isAffineOpen_subschemeChart (atlasInclusion d F) i).primeIdealOf ⟨z,hz⟩).asIdeal ∧
          ∀ f, b (chartCoeffMap d F L i f) = algebraMap E L (a₀ f)) ∧
        ∀ N : ℕ,
          AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal (atlasAnticanonical d H)) y ≤
            IsLocalRing.maximalIdeal ((atlasScheme d H).presheaf.stalk y)^N ↔
          AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal (atlasAnticanonical d G)) x ≤
            IsLocalRing.maximalIdeal ((atlasScheme d G).presheaf.stalk x)^N := by
  intro G H
  intro wE aE wK aK wL aL
  letI := wE
  letI := aE
  letI := wK
  letI := aK
  letI := wL
  letI := aL
  intro x hx a point values
  obtain ⟨z,hz,a₀,closed₀,prime₀,originalOrder⟩ :=
    completeBase_original_mark_descends d F K i v₀ x hx a point values
  obtain ⟨y,hy,b,closed,prime,evaluation,upperOrder⟩ :=
    completeBase_marked_stalk_powers d F L i z hz a₀ prime₀
  refine ⟨y,hy,b,closed,prime,⟨z,hz,a₀,closed₀,prime₀,evaluation⟩,?_⟩
  intro N
  exact (upperOrder N).trans (originalOrder N)

end FanoThreefolds.PanelE.PointProjAtlas
