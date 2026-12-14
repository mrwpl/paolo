import FanoThreefolds.PanelEPointMarkedEvaluation
import FanoThreefolds.PanelEPointProjAtlasMarkedIdeal

noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas
universe u v
variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ) (F : ∀ b, polyGrading k n (d b))
  (K : Type v) [Field K] [Algebra k K]
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra chartAlgebra

/-- An upper rational chart evaluation is determined by its restriction to the lower chart. -/
theorem extended_chart_evaluation_ext (i : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    ∀ (a b : chartSections d G i →ₐ[K] K),
      (∀ f, a (chartCoeffMap d F K i f) = b (chartCoeffMap d F K i f)) → a = b := by
  intro G a b agrees
  let e := chartScalarExtension d F K i
  apply AlgHom.ext
  intro s
  obtain ⟨w,rfl⟩ := e.surjective s
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c r =>
    have h : a (e (1 ⊗ₜ[k] r)) = b (e (1 ⊗ₜ[k] r)) := agrees r
    let fa := a.toLinearMap.comp e.toLinearEquiv.toLinearMap
    let fb := b.toLinearMap.comp e.toLinearEquiv.toLinearMap
    change fa (c ⊗ₜ[k] r) = fb (c ⊗ₜ[k] r)
    rw [tmul_eq_smul_one_tmul c r, fa.map_smul, fb.map_smul]
    exact congrArg (fun t : K => c • t) h

/-- If the coordinates of a specified upper mark descend, its precise
stalk-power test on the complete anticanonical base descends with it. -/
theorem completeBase_original_mark_descends (i : Fin (n+1)) (v : Fin n → k) :
    let G := extendForms d F (algebraMap k K)
    ∀ [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (canonicalBundle (atlasStructure d F))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d F) (atlasAnticanonical d F)]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (canonicalBundle (atlasStructure d G))]
      [Stacks.Ample.IsInvertibleModule (atlasScheme d G) (atlasAnticanonical d G)]
      (y : atlasScheme d G) (hy : y ∈ atlasOpen d G i) (a : chartSections d G i →ₐ[K] K),
      RingHom.ker a = ((isAffineOpen_subschemeChart (atlasInclusion d G) i).primeIdealOf ⟨y,hy⟩).asIdeal →
      (∀ p, a (sourcePresentation d G i p) = MvPolynomial.aeval ((algebraMap k K) ∘ v) p) →
      ∃ (x : atlasScheme d F) (hx : x ∈ atlasOpen d F i) (b : chartSections d F i →ₐ[k] k),
        IsClosed ({x} : Set (atlasScheme d F)) ∧
        RingHom.ker b = ((isAffineOpen_subschemeChart (atlasInclusion d F) i).primeIdealOf ⟨x,hx⟩).asIdeal ∧
        ∀ N : ℕ,
          AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal (atlasAnticanonical d F)) x ≤
              IsLocalRing.maximalIdeal ((atlasScheme d F).presheaf.stalk x)^N ↔
          AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal (atlasAnticanonical d G)) y ≤
              IsLocalRing.maximalIdeal ((atlasScheme d G).presheaf.stalk y)^N := by
  intro G
  intro lowW lowA highW highA
  letI := lowW
  letI := lowA
  letI := highW
  letI := highA
  intro y hy a point vals
  obtain ⟨b,_,restrict⟩ := exists_marked_evaluation_of_coordinates d F K i v a vals
  letI : LocallyOfFiniteType (atlasStructure d F) := atlasStructure_locallyOfFiniteType d F
  letI : JacobsonSpace (atlasScheme d F) := LocallyOfFiniteType.jacobsonSpace (atlasStructure d F)
  obtain ⟨x,hx,closed,px⟩ := exists_closed_point_of_affine_evaluation
    (isAffineOpen_subschemeChart (atlasInclusion d F) i) b
  obtain ⟨z,hz,c,_,pc,extension,order⟩ := completeBase_marked_stalk_powers d F K i x hx b px.symm
  have agree (t : chartSections d F i) : c (chartCoeffMap d F K i t) = a (chartCoeffMap d F K i t) :=
    (extension t).trans (restrict t).symm
  have same : c = a := extended_chart_evaluation_ext d F K i c a agree
  have sameRing : c.toRingHom = a.toRingHom :=
    congrArg (fun f : chartSections d G i →ₐ[K] K => f.toRingHom) same
  have kernels : RingHom.ker c.toRingHom = RingHom.ker a.toRingHom :=
    congrArg (fun f : chartSections d G i →+* K => RingHom.ker f) sameRing
  let V := atlasOpen d G i
  have aff : IsAffineOpen V := isAffineOpen_subschemeChart (atlasInclusion d G) i
  have prime : aff.primeIdealOf ⟨z,hz⟩ = aff.primeIdealOf ⟨y,hy⟩ :=
    PrimeSpectrum.ext (pc.symm.trans (kernels.trans point))
  have zy : z = y :=
    (aff.fromSpec_primeIdealOf ⟨z,hz⟩).symm.trans
      ((congrArg (fun p : PrimeSpectrum (chartSections d G i) => aff.fromSpec p) prime).trans
        (aff.fromSpec_primeIdealOf ⟨y,hy⟩))
  refine ⟨x,hx,b,closed,px.symm,fun N => ?_⟩
  let test (q : atlasScheme d G) : Prop :=
    AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal (atlasAnticanonical d G)) q ≤
      IsLocalRing.maximalIdeal ((atlasScheme d G).presheaf.stalk q) ^ N
  have sameTest : test z = test y := congrArg test zy
  exact (order N).symm.trans ⟨sameTest.mp, sameTest.mpr⟩

end FanoThreefolds.PanelE.PointProjAtlas
