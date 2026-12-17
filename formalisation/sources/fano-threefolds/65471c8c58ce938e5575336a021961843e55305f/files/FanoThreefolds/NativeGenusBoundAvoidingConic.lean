import FanoThreefolds.NativeGenusBoundConicAvoidance
import FanoThreefolds.NativeGenusBoundPrimitiveChart
import FanoThreefolds.NativeGenusBoundConicScheme

/-! Select a marked plane conic over the original field that misses
the common zeros of two prescribed independent linear forms. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelB.LinearSection

universe u
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine Conic Projection LowGenus Point

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : Scheme.{u}} {m n : ℕ}

private theorem mark_zero (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (b : Fin (m+1)) (z : Fin (m+1) → K) (L : polyGrading k m 1) (zero : aeval z L.val = 0) :
    letI := chartAlgebra j b
    ∀ ψ : chart j b →ₐ[k] K, (∀ i, ψ (coordRatio j b i) = z i / z b) →
      normalized j b L.val ∈ RingHom.ker ψ := by
  letI := chartAlgebra j b
  intro ψ acts
  have eq : (fun i => ψ (coordRatio j b i)) = (fun i => (z b)⁻¹ * z i) := by
    funext i
    rw [acts,div_eq_mul_inv,mul_comm]
  apply RingHom.mem_ker.mpr
  rw [← evaluate_ratios,comp_aeval_apply,eq]
  exact (Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
    (algebraMap k K) z (z b)⁻¹ L.property).trans
      ((congrArg ((z b)⁻¹ ^ (1 : ℕ) * ·) zero).trans (mul_zero _))

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 550000 in
theorem pair_open (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (m+1)) (L M : One k m)
    (nz : L ≠ 0) (off : M ∉ Submodule.span k {L}) :
    letI := chartAlgebra j a
    ∃ h : chart j a, h ≠ 0 ∧ ∀ ρ : chart j a →ₐ[k] k, ρ h ≠ 0 →
      ∀ y z : Fin (m+1) → k,
        (∃ i l, minor a i l (fun t => ρ (coordRatio j a t)) y z ≠ 0) →
        LiesOn (equations j) (fun t => ρ (coordRatio j a t)) y z →
        aeval z L.val = 0 → aeval z M.val ≠ 0 := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  let T : Set (MvPolynomial (Fin (m+1)) k) := {L.val,M.val}
  obtain ⟨h,nh,good⟩ := endpoint_open a (coordRatio j a) (equations j) T
    fun K _ _ _ ρ inj y z rank onY zeros => by
      let x := fun t => ρ (coordRatio j a t)
      have xa : x a = 1 := (congrArg ρ (normalized_self j a)).trans (map_one _)
      obtain ⟨b,nb⟩ := nonzero_last rank
      obtain ⟨ψ,acts,wide⟩ := endpoint_dimension j s dim comp a x y z xa rank onY ρ inj
        (fun _ => rfl) b nb
      letI := chartAlgebra j b
      letI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
      have left := mark_zero j b z L (zeros _ (Set.mem_insert _ _)) ψ acts
      have right := mark_zero j b z M (zeros _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ψ acts
      exact wide.not_ge (common_zero_dimension s dim v j comp b L M nz off (RingHom.ker ψ) left right)
  refine ⟨h,nh,?_⟩
  intro ρ hρ y z rank onY left right
  apply good ρ hρ y z rank onY
  intro G mem
  rcases Set.mem_insert_iff.mp mem with rfl | r
  · exact left
  · rw [Set.mem_singleton_iff.mp r]
    exact right

/-- These two alternatives cover the finite chart and its point at infinity. -/
def Misses (L M : One k m) (x y z : Fin (m+1) → k) : Prop :=
  (aeval z L.val = 0 → aeval z M.val ≠ 0) ∧
  ∀ t : k, aeval (atPoint x y z t) L.val = 0 → aeval (atPoint x y z t) M.val ≠ 0

private theorem misses_of_endpoint (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    (a : Fin (m+1)) (x y z : Fin (m+1) → k) (L M : One k m)
    (xa : x a = 1) (live : aeval x L.val ≠ 0)
    (rank : ∃ i l, minor a i l x y z ≠ 0) (onY : LiesOn (equations j) x y z)
    (good : ∀ u w : Fin (m+1) → k, (∃ i l, minor a i l x u w ≠ 0) →
      LiesOn (equations j) x u w → aeval w L.val = 0 → aeval w M.val ≠ 0) :
    Misses L M x y z := by
  refine ⟨good y z rank onY,?_⟩
  intro t zero
  have nt : t ≠ 0 := by
    intro ht
    subst t
    have eq : atPoint x y z 0 = x := by funext i; simp [atPoint]
    exact live (eq ▸ zero)
  have hom : ∀ G ∈ equations j, ∃ d, G.IsHomogeneous d := by
    rintro _ ⟨d,F,rfl,_⟩
    exact ⟨d,F.property⟩
  obtain ⟨u,nz,van⟩ := move_to_infinity (equations j) hom xa rank onY t nt
  exact good u _ nz van zero

set_option maxHeartbeats 850000 in
/-- The supplied complete embedding contains a smooth plane conic on
which the specified pencil is everywhere defined. The first mark may
be chosen on any prescribed principal open of the chart. -/
theorem avoiding_conic (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+7)) (L M : One k (n+6))
    (nz : L ≠ 0) (off : M ∉ Submodule.span k {L}) (r : chart j a) (nr : r ≠ 0) :
    letI := chartAlgebra j a
    ∃ (ρ : chart j a →ₐ[k] k) (x y z : Fin (n+7) → k)
      (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
      (f : (standard k).subscheme ⟶ Y),
      ρ r ≠ 0 ∧ x a = 1 ∧ (∀ t, ρ (coordRatio j a t) = x t) ∧
      (∃ i l, minor a i l x y z ≠ 0) ∧ LiesOn (equations j) x y z ∧
      aeval x L.val ≠ 0 ∧ Misses L M x y z ∧
      IsClosedImmersion f ∧ f ≫ j = (standard k).subschemeι ≫ embedding (planeRows x y z) span ∧
      ∃ (d : ℕ) (G : Fin d → One k (n+6)), LinearIndependent k G ∧
        f.ker = hyperplaneSystem j G := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨h,nh,good⟩ := pair_open s dim v j comp a L M nz off
  obtain ⟨F,l,_,each,nl,away,hit⟩ := conic_open s dim j a v large comp
  have nonzero : normalized j a L.val ≠ 0 := fun eq =>
    nz (linear_zero_of_mem_genericPrime j comp.2.2.1 L ((normalized_zero_iff j a 1 L).mp eq))
  obtain ⟨ρ,hρ⟩ := rational_away k ((r * h) * (l * normalized j a L.val))
    (mul_ne_zero (mul_ne_zero nr nh) (mul_ne_zero nl nonzero))
  simp only [map_mul] at hρ
  have hr := left_ne_zero_of_mul (left_ne_zero_of_mul hρ)
  have alive := right_ne_zero_of_mul (left_ne_zero_of_mul hρ)
  have hl := left_ne_zero_of_mul (right_ne_zero_of_mul hρ)
  obtain ⟨p,inside,overk,cl,acts,rep,curve⟩ := hit ρ hl
  let x (t : Fin (n+7)) := ρ (coordRatio j a t)
  have xa : x a = 1 := (congrArg ρ (normalized_self j a)).trans (map_one _)
  have live : aeval x L.val ≠ 0 := by
    have eq : ρ (normalized j a L.val) = aeval x L.val := by
      rw [← evaluate_ratios,comp_aeval_apply]
    exact eq.symm.trans_ne (right_ne_zero_of_mul (right_ne_zero_of_mul hρ))
  have avoid : Avoids a x F := by
    intro K _ _ b pivot eqs tangent
    let τ : chart j a →ₐ[k] K := (Algebra.ofId k K).comp ρ
    have hτ : τ l ≠ 0 := fun zero =>
      hl ((map_eq_zero_iff (algebraMap k K) (algebraMap k K).injective).mp zero)
    exact away K τ hτ b pivot eqs tangent
  obtain ⟨y,z,rank,onY⟩ := of_through_conic s (sheafDual (canonicalBundle s))
    j comp.1 comp.2.1.some a x xa p rep curve F each avoid
  have miss := misses_of_endpoint j a x y z L M xa live rank onY (good ρ alive)
  have first (t) : aeval x (F t).val = 0 :=
    (rep 2 (F t)).mpr (mem_imagePrime_of_equation j 2 (F t) (each t)
      (p (genericPoint (Spec (.of k)))))
  have along (t) : aeval (binary x y z) (F t).val = 0 := onY _ (equation_mem j (F t) (each t))
  have avoid' : ∀ b : Fin (n+7) → k, b a = 0 → (∀ t, aeval b (F t).val = 0) →
      (∀ t, directional x b (F t).val = 0) → b = 0 := by
    simpa only [Algebra.algebraMap_self_apply] using avoid k
  obtain ⟨i,w,nw⟩ := rank
  obtain ⟨t,yes⟩ := nonzero_restriction x y z a i w xa nw F first along avoid'
  have span := planeRows_span a i w x y z xa nw
  obtain ⟨f,closed,fac,ker⟩ := plane_section j x y z span onY (F t) (each t) (first t) yes
  exact ⟨ρ,x,y,z,span,f,hr,xa,fun _ => rfl,⟨i,w,nw⟩,onY,live,miss,closed,fac,ker⟩

end FanoThreefolds.PanelE.GenusBound.GenericConic
