import FanoThreefolds.PanelEPointClosedBaseDimension

open AlgebraicGeometry
open scoped TensorProduct

namespace FanoThreefolds.PanelE

universe u v w t z

/-- A coefficient extension of an ideal on a finite-type affine chart preserves
the Krull dimension of its quotient, in any ring presentation of the upper chart. -/
theorem pointBase_dimension_of_mapped_chart_ideal
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    {R : Type w} {S : Type t} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra.FiniteType k R]
    (e : K ⊗[k] R ≃+* S) (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (factor : f = e.toRingHom.comp (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom)
    (mapped : I.map f = J) : ringKrullDim (R ⧸ I) = ringKrullDim (S ⧸ J) := by
  let inc : R →+* K ⊗[k] R := (Algebra.TensorProduct.includeRight : R →ₐ[k] K ⊗[k] R).toRingHom
  have eqIdeal : J = (I.map inc).map e.toRingHom :=
    mapped.symm.trans ((congrArg (fun h : R →+* S => I.map h) factor).trans
      (Ideal.map_map (I := I) inc e.toRingHom).symm)
  exact (pointBase_quotientChartDimension_fieldExtension k K R I).symm.trans
    (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (I.map inc) J e eqIdeal))

private theorem covered_by_affine_chart {X : Scheme.{w}} {ι : Type z}
    (U : ι → X.affineOpens) (cover : ⨆ i, (U i).1 = ⊤) (x : X) :
    ∃ i, x ∈ (U i).1 := by
  have h : x ∈ ⨆ i, (U i).1 := by
    rw [cover]
    trivial
  exact TopologicalSpace.Opens.mem_iSup.mp h

/-- Compare closed subschemes on corresponding affine covers. The maps on the
actual defining ideals are the right factor inclusions into the tensor product
followed by the given upper chart isomorphisms. -/
theorem pointBase_dimension_of_mapped_chart_ideals
    (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{w}} {Y : Scheme.{t}} (I : X.IdealSheafData) (J : Y.IdealSheafData)
    {ι : Type z} (U : ι → X.affineOpens) (V : ι → Y.affineOpens)
    (coverU : ⨆ i, (U i).1 = ⊤) (coverV : ⨆ i, (V i).1 = ⊤)
    [∀ i, Algebra k Γ(X,(U i).1)] [∀ i, Algebra.FiniteType k Γ(X,(U i).1)]
    (e : ∀ i, K ⊗[k] Γ(X,(U i).1) ≃+* Γ(Y,(V i).1))
    (f : ∀ i, Γ(X,(U i).1) →+* Γ(Y,(V i).1))
    (factor : ∀ i, f i = (e i).toRingHom.comp
      (Algebra.TensorProduct.includeRight : Γ(X,(U i).1) →ₐ[k] K ⊗[k] Γ(X,(U i).1)).toRingHom)
    (mapped : ∀ i, (I.ideal (U i)).map (f i) = J.ideal (V i)) :
    topologicalKrullDim I.subscheme = topologicalKrullDim J.subscheme := by
  have charts (i : ι) : ringKrullDim (Γ(X,(U i).1) ⧸ I.ideal (U i)) =
      ringKrullDim (Γ(Y,(V i).1) ⧸ J.ideal (V i)) :=
    pointBase_dimension_of_mapped_chart_ideal k K (e i) (I.ideal (U i)) (J.ideal (V i))
      (f i) (factor i) (mapped i)
  exact (pointBase_dimension_on_affineCharts I U (covered_by_affine_chart U coverU)).trans
    ((iSup_congr charts).trans
      (pointBase_dimension_on_affineCharts J V (covered_by_affine_chart V coverV)).symm)

end FanoThreefolds.PanelE
