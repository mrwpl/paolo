import FanoThreefolds.PanelEPointAtlasFiniteType
import FanoThreefolds.PanelEPointMarkedIdealTransport
import FanoThreefolds.PanelEPointProjAtlasBaseChangeIdeal

noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

attribute [local instance] chartAlgebra

/-- Given the original closed mark and its rational chart evaluation, there is
a corresponding closed point on the upper scheme. Simultaneously, the
structure-sheaf stalks of the complete anticanonical base ideals have the same
order for every power, in particular for the square of the maximal ideal. -/
theorem completeBase_marked_stalk_powers {k : Type u} [Field k] {n m : ℕ}
    (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l)) (K : Type v) [Field K] [Algebra k K]
    (i : Fin (n+1)) (x : atlasScheme d F) (hx : x ∈ atlasOpen d F i)
    (a : chartSections d F i →ₐ[k] k)
    (point : RingHom.ker a =
      ((isAffineOpen_subschemeChart (atlasInclusion d F) i).primeIdealOf ⟨x,hx⟩).asIdeal) :
    let G := extendForms d F (algebraMap k K)
    ∀ [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (canonicalBundle (atlasStructure d F))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (atlasAnticanonical d F)]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (canonicalBundle (atlasStructure d G))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (atlasAnticanonical d G)],
    ∃ (y : atlasScheme d G) (hy : y ∈ atlasOpen d G i) (b : chartSections d G i →ₐ[K] K),
      IsClosed ({y} : Set (atlasScheme d G)) ∧
      RingHom.ker b = ((isAffineOpen_subschemeChart (atlasInclusion d G) i).primeIdealOf ⟨y,hy⟩).asIdeal ∧
      (∀ f, b (chartCoeffMap d F K i f) = algebraMap k K (a f)) ∧
      ∀ n : ℕ,
        AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal (atlasAnticanonical d G)) y ≤
            IsLocalRing.maximalIdeal ((atlasScheme d G).presheaf.stalk y) ^ n ↔
        AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal (atlasAnticanonical d F)) x ≤
            IsLocalRing.maximalIdeal ((atlasScheme d F).presheaf.stalk x) ^ n := by
  intro G
  intro hw ha hw' ha'
  letI := hw
  letI := ha
  letI := hw'
  letI := ha'
  let U : (atlasScheme d F).affineOpens :=
    ⟨atlasOpen d F i,isAffineOpen_subschemeChart (atlasInclusion d F) i⟩
  let V : (atlasScheme d G).affineOpens :=
    ⟨atlasOpen d G i,isAffineOpen_subschemeChart (atlasInclusion d G) i⟩
  let e : CoefficientChange.RingComparison (chartAlgebra d F i) (chartAlgebra d G i) :=
    chartScalarExtension d F K i
  have he : CoefficientChange.ringMap e = chartCoeffMap d F K i := rfl
  let I := fixedCompleteBaseIdeal (atlasAnticanonical d F)
  let J := fixedCompleteBaseIdeal (atlasAnticanonical d G)
  have hIJ : (I.ideal U).map (chartCoeffMap d F K i) = J.ideal V := completeBaseIdeal_chart_extension d F K i
  letI : LocallyOfFiniteType (atlasStructure d G) := atlasStructure_locallyOfFiniteType d G
  letI : JacobsonSpace (atlasScheme d G) := LocallyOfFiniteType.jacobsonSpace (atlasStructure d G)
  exact exists_marked_point_stalk_powers_of_chart (k := k) (K := K)
    (p := chartAlgebra d F i) (q := chartAlgebra d G i)
    I J U V e (chartCoeffMap d F K i) he hIJ x hx a point

end FanoThreefolds.PanelE.PointProjAtlas
