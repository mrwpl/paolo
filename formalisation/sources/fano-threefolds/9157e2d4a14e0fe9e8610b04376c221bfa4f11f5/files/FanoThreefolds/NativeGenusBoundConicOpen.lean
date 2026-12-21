import FanoThreefolds.NativeGenusBoundMarkedConic

/-! Uniform conics over a principal open in an actual projective chart.
This allows extra open conditions at the marked point. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open Projection GenericLine LowGenus

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance conicOpenTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}} {n : ℕ}
  (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
  (dim : topologicalKrullDim Y = 3)
  (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
  (a : Fin (n+7))

set_option maxHeartbeats 850000 in
/-- One open works simultaneously for all original-field rational points.
Its quadrics exclude a common direction even after scalar extension. -/
theorem conic_open (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (comp : CompletePolarization s j) :
    letI := chartAlgebra j a
    letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    ∃ (F : Fin (count n) → polyGrading k (n+6) 2) (h : chart j a),
      LinearIndependent k F ∧ (∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) ∧ h ≠ 0 ∧
      (∀ (K : Type u) [Field K] [Algebra k K] (ρ : chart j a →ₐ[k] K), ρ h ≠ 0 →
        ∀ b : Fin (n+7) → K, b a = 0 → (∀ i, aeval b (F i).val = 0) →
          (∀ i, directional (fun t => ρ (coordRatio j a t)) b (F i).val = 0) → b = 0) ∧
      ∀ ρ : chart j a →ₐ[k] k, ρ h ≠ 0 →
        ∃ (p : Spec (.of k) ⟶ Y) (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a),
          p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧
          (p.appLE (subschemeChart j a) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom =
            ρ.toRingHom ∧
          presents k ((p ≫ j) (genericPoint (Spec (.of k)))) (fun t => ρ (coordRatio j a t)) ∧
          ThroughConic s (sheafDual (canonicalBundle s)) p := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨F,h,ind,each,nz,away⟩ := direction_open.{u,u} s dim v j comp a
  refine ⟨F,h,ind,each,nz,away,?_⟩
  intro ρ hρ
  obtain ⟨p,inside,overSpec,acts⟩ := realize_chart j a ρ
  have overk : p ≫ s = 𝟙 _ := by rw [← comp.1]; exact overSpec
  letI closed : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id s p overk
  let x (t : Fin (n+7)) := ρ (coordRatio j a t)
  have xa : x a = 1 := (congrArg ρ (normalized_self j a)).trans (map_one _)
  have rep := point_presents a x j p overSpec inside
    (fun t => DFunLike.congr_fun acts (coordRatio j a t))
  refine ⟨p,inside,overk,closed,acts,rep,?_⟩
  have avoid : ∀ (K : Type u) [Field K] [Algebra k K] (b : Fin (n+7) → K), b a = 0 →
      (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional (fun t => algebraMap k K (x t)) b (F i).val = 0) → b = 0 := by
    intro K _ _ b pivot eqs tangent
    let τ : chart j a →ₐ[k] K := (Algebra.ofId k K).comp ρ
    have hτ : τ h ≠ 0 := fun z => hρ ((map_eq_zero_iff (algebraMap k K) (algebraMap k K).injective).mp z)
    exact away K τ hτ b pivot eqs tangent
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker (point_ker_nonzero p dim)
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  letI cart : IsEffectiveCartierDivisor (p.ker.comap f) :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  have eq := polar_base_ideal j p a x xa rep F each avoid f
  obtain ⟨M,im,⟨e⟩,gen⟩ := hyperplane_residual j (sheafDual (canonicalBundle s))
    comp.2.1.some f (E^2) (fun i => polarForm x (F i)) eq
  letI := im
  exact conic_of_generated_point s dim v large p overk M e gen

/-- A further principal-open constraint may be imposed without changing
the supplied projective embedding or the field. -/
theorem conic_away (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (comp : CompletePolarization s j) (t : chart j a) (nt : t ≠ 0) :
    letI := chartAlgebra j a
    letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    ∃ (ρ : chart j a →ₐ[k] k) (p : Spec (.of k) ⟶ Y) (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a),
      ρ t ≠ 0 ∧ p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧
      (p.appLE (subschemeChart j a) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom =
        ρ.toRingHom ∧ ThroughConic s (sheafDual (canonicalBundle s)) p := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  obtain ⟨_,h,_,_,nh,_,hit⟩ := conic_open s dim j a v large comp
  obtain ⟨ρ,hρ⟩ := rational_away k (t*h) (mul_ne_zero nt nh)
  rw [map_mul] at hρ
  obtain ⟨p,inside,overk,cl,acts,_,curve⟩ := hit ρ (right_ne_zero_of_mul hρ)
  exact ⟨ρ,p,inside,left_ne_zero_of_mul hρ,overk,cl,acts,curve⟩

end FanoThreefolds.PanelE.GenusBound.Point
