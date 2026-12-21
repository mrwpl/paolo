import FanoThreefolds.NativeGenusBoundGenericPoint
import FanoThreefolds.NativeGenusBoundElimination
import FanoThreefolds.NativeGenusSevenConstructionAffineEvaluation

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelE.LowGenus

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericLine
open Projection
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k] {Y : Scheme.{u}} {n m : ℕ}

section Chart

variable (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) (a : Fin (m+1))

/-- Evaluating a homogeneous polynomial at the chart ratios is the
given dehomogenization map, including on constant polynomials. -/
theorem evaluate_ratios :
    letI := chartAlgebra j a
    ∀ f : MvPolynomial (Fin (m+1)) k, aeval (coordRatio j a) f = normalized j a f := by
  letI := chartAlgebra j a
  let τ : MvPolynomial (Fin (m+1)) k →ₐ[k] chart j a :=
    { normalized j a with commutes' := normalized_C j a }
  have eq : aeval (R := k) (coordRatio j a) = τ := by
    ext i
    exact (aeval_X _ i).trans (normalized_X j a i).symm
  exact fun f => DFunLike.congr_fun eq f

variable [IsClosedImmersion j]

theorem represents_generic [IsIntegral Y] [Nonempty (subschemeChart j a)]
    {K : Type v} [Field K] [Algebra k K] :
    letI := chartAlgebra j a
    ∀ ρ : chart j a →ₐ[k] K, Function.Injective ρ →
      presents k (j (genericPoint Y)) (fun i => ρ (coordRatio j a i)) := by
  letI := chartAlgebra j a
  intro ρ inj d f
  rw [← comp_aeval_apply (coordRatio j a) ρ,evaluate_ratios,map_eq_zero_iff ρ inj]
  exact normalized_zero_iff j a d f

/-- The affine evaluation is realized by a morphism over the original
field with exactly the prescribed values on the chart. -/
theorem realize_chart :
    letI := chartAlgebra j a
    ∀ ρ : chart j a →ₐ[k] k,
      ∃ (y : Spec (.of k) ⟶ Y) (inside : ⊤ ≤ y ⁻¹ᵁ subschemeChart j a),
        y ≫ j ≫ projToSpecCoeff k m = 𝟙 _ ∧
        (y.appLE (subschemeChart j a) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom =
          ρ.toRingHom := by
  letI := chartAlgebra j a
  intro ρ
  let s := j ≫ projToSpecCoeff k m
  let U := subschemeChart j a
  let κ := Scheme.ΓSpecIso (.of k)
  let e : Γ(Y,U) ⟶ CommRingCat.of k := CommRingCat.ofHom ρ.toRingHom
  obtain ⟨y,h,eq⟩ := GenusSeven.Orthogonal.affine_evaluation (T := Spec (.of k))
    U (isAffineOpen_subschemeChart j a) (e ≫ κ.inv)
  refine ⟨y,h,?_,?_⟩
  · change y ≫ s = 𝟙 _
    apply ext_to_Spec
    have apps : (y ≫ s).appTop = s.appLE ⊤ U le_top ≫ y.appLE U ⊤ h :=
      ((y ≫ s).app_eq_appLE (U := ⊤)).trans
        (Scheme.Hom.appLE_comp_appLE y s ⊤ U ⊤ le_top h).symm
    have coeff : openCoeffHom s U ≫ e = 𝟙 (CommRingCat.of k) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact ρ.commutes c
    let idk : Spec (.of k) ⟶ Spec (.of k) := 𝟙 _
    change κ.inv ≫ (y ≫ s).appTop = κ.inv ≫ idk.appTop
    rw [apps,eq,← Category.assoc,← Category.assoc,show (κ.inv ≫ s.appLE ⊤ U le_top) ≫ e =
      𝟙 _ from coeff]
    simp [idk]
  · have value : y.appLE U ⊤ h ≫ κ.hom = e := by rw [eq,Category.assoc,κ.inv_hom_id,Category.comp_id]
    exact congrArg CommRingCat.Hom.hom value

end Chart

private theorem direction_values {A : Type u} [CommRing A] [Algebra k A]
    {K : Type v} [Field K] [Algebra k K] (ρ : A →ₐ[k] K)
    (x : Fin (m+1) → A) (b : Fin (m+1) → K) (G : MvPolynomial (Fin (m+1)) k) :
    (∑ t, b t * ρ (aeval x (pderiv t G))) = directional (fun t => ρ (x t)) b G := by
  simp only [directional,comp_aeval_apply]

section Geometry
variable [IsAlgClosed k] [CharZero k] (s : Y ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+7))

include v comp

/-- On a principal open in the actual affine chart the quadrics of
the image and their polar equations have no common nonzero direction.
The conclusion is stable under arbitrary extensions of the field. -/
theorem direction_open [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ (F : Fin (count n) → polyGrading k (n+6) 2) (p : chart j a),
      LinearIndependent k F ∧ (∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) ∧ p ≠ 0 ∧
      ∀ (K : Type v) [Field K] [Algebra k K] (ρ : chart j a →ₐ[k] K),
        ρ p ≠ 0 → ∀ b : Fin (n+7) → K, b a = 0 →
        (∀ i, aeval b (F i).val = 0) →
        (∀ i, directional (fun t => ρ (coordRatio j a t)) b (F i).val = 0) → b = 0 := by
  letI := chartAlgebra j a
  obtain ⟨F,ind,each,U,gen,only⟩ := quadratic_component s dim v j comp
  let L (i : Fin (count n)) (t : Fin (n+7)) :=
    aeval (coordRatio j a) (pderiv t (F i).val)
  obtain ⟨p,nz,away⟩ := avoid_directions.{u,v} a (fun i => (F i).val) L
    fun K _ _ ρ inj b pivot eqs linear => by
      let x (t : Fin (n+7)) := ρ (coordRatio j a t)
      have rep : presents k (j (genericPoint Y)) x := represents_generic j a ρ inj
      have first (i) := mem_imagePrime_of_equation j 2 (F i) (each i) (genericPoint Y)
      have tangent (i) : directional x b (F i).val = 0 :=
        (direction_values ρ (coordRatio j a) b (F i).val).symm.trans (linear i)
      have line := line_on_component x b _ _ rep F (only _ gen) first eqs tangent
      have one : x a = 1 := (congrArg ρ (normalized_self j a)).trans (map_one _)
      funext t
      by_contra ne
      have minor : x a * b t - x t * b a ≠ 0 := by
        rw [one,pivot,one_mul,mul_zero,sub_zero]
        exact ne
      exact no_generic_line j a t s dim comp x b rep minor line
  refine ⟨F,p,ind,each,nz,?_⟩
  intro K _ _ ρ hρ b pivot eqs tangent
  exact away K ρ hρ b pivot eqs fun i =>
    (direction_values ρ (coordRatio j a) b (F i).val).trans (tangent i)

set_option maxHeartbeats 500000 in
/-- A rational centre on the given threefold, with its actual coordinate
values and with no common quadratic direction on the tangent space. -/
theorem tangent_centre :
    ∃ (F : Fin (count n) → polyGrading k (n+6) 2)
      (y : Spec (.of k) ⟶ Y) (inside : ⊤ ≤ y ⁻¹ᵁ subschemeChart j a) (x : Fin (n+7) → k),
      LinearIndependent k F ∧ (∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) ∧
      y ≫ s = 𝟙 _ ∧
      (∀ t, (y.appLE (subschemeChart j a) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
        (coordRatio j a t) = x t) ∧
      x a = 1 ∧
      (∀ d, ∀ G : polyGrading k (n+6) d, PanelG.RegularCut.equationIdeal G ≤ j.ker →
        aeval x G.val = 0) ∧
      ∀ (K : Type v) [Field K] [Algebra k K] (b : Fin (n+7) → K), b a = 0 →
        (∀ i, aeval b (F i).val = 0) →
        (∀ i, directional (fun t => algebraMap k K (x t)) b (F i).val = 0) → b = 0 := by
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  obtain ⟨F,p,ind,each,nz,away⟩ := direction_open.{u,v} s dim v j comp a
  obtain ⟨ρ,hρ⟩ := rational_away k p nz
  obtain ⟨y,inside,overk,acts⟩ := realize_chart j a ρ
  let x (t : Fin (n+7)) := ρ (coordRatio j a t)
  refine ⟨F,y,inside,x,ind,each,?_,?_,?_,?_,?_⟩
  · rw [← comp.1]
    exact overk
  · intro t
    exact DFunLike.congr_fun acts (coordRatio j a t)
  · exact (congrArg ρ (normalized_self j a)).trans (map_one _)
  · intro d G h
    let P (e : ℕ) : Prop := ∀ T : polyGrading k (n+6) e,
      PanelG.RegularCut.equationIdeal T ≤ j.ker → ∀ y : Y, T.val ∈ (j y).asHomogeneousIdeal
    have mem : P d := Eq.mp (congrArg P (Nat.mul_one d))
      (show P (d * 1) from mem_imagePrime_of_equation j d)
    have zero := (normalized_zero_iff j a d G).mpr (mem G h (genericPoint Y))
    exact (comp_aeval_apply (coordRatio j a) ρ G.val).symm.trans
      ((congrArg ρ ((evaluate_ratios j a G.val).trans zero)).trans (map_zero _))
  · intro K _ _ b pivot eqs tangent
    let τ : chart j a →ₐ[k] K := (Algebra.ofId k K).comp ρ
    have nz' : τ p ≠ 0 := fun h => hρ ((map_eq_zero_iff (algebraMap k K) (algebraMap k K).injective).mp h)
    exact away K τ nz' b pivot eqs tangent

end Geometry
end
end FanoThreefolds.PanelE.GenusBound.GenericLine
