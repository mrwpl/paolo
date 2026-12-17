import FanoThreefolds.NativeGenusBoundConicOpen
import FanoThreefolds.NativeGenusBoundConicCoordinates
import FanoThreefolds.NativeGenusBoundConicIncidence

/-! Original-field selection of a marked quadratic parametrization
admitting all infinitesimal marked motions in the given threefold. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open GenericLine Projection LowGenus Point

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y : Scheme.{u}} {m n : ℕ}

def equations (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) :
    Set (MvPolynomial (Fin (m+1)) k) :=
  { G | ∃ d : ℕ, ∃ H : polyGrading k m d, H.val = G ∧ PanelG.RegularCut.equationIdeal H ≤ j.ker }

theorem equation_mem (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m))
    {d : ℕ} (H : polyGrading k m d) (ker : PanelG.RegularCut.equationIdeal H ≤ j.ker) :
    H.val ∈ equations j := ⟨d,H,rfl,ker⟩

set_option maxHeartbeats 550000 in
theorem of_through_conic [IsAlgClosed k] (s : Y ⟶ Spec (.of k)) [IsProper s]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion j]
    (comm : j ≫ projToSpecCoeff k m = s) (pol : PanelG.RegularCut.cutTwist j 1 ≅ H)
    (a : Fin (m+1)) (x : Fin (m+1) → k) (xa : x a = 1)
    (p : Spec (.of k) ⟶ Y)
    (rep : presents k ((p ≫ j) (genericPoint (Spec (.of k)))) x)
    (curve : ThroughConic s H p) {J : Type} (F : J → polyGrading k m 2)
    (each : ∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) (avoid : Avoids a x F) :
    ∃ y z : Fin (m+1) → k, (∃ i l, minor a i l x y z ≠ 0) ∧ LiesOn (equations j) x y z := by
  obtain ⟨B,d,intB,mark,deg⟩ := curve
  letI : IsIntegral B.subscheme := intB
  have mem : p (IsLocalRing.closedPoint k) ∈ (B.support : Set Y) := mark
  rw [← B.range_subschemeι] at mem
  obtain ⟨q,hq⟩ := mem
  have e : (B.subschemeι ≫ j) q = (p ≫ j) (genericPoint (Spec (.of k))) := by
    change j (B.subschemeι q) = j (p (genericPoint (Spec (.of k))))
    rw [hq]
    exact congrArg (fun o => j (p o)) (Subsingleton.elim _ _)
  have atq : presents k ((B.subschemeι ≫ j) q) x := by rw [e]; exact rep
  have degree := embedded_degree s H j comm pol B.subschemeι d deg
  have sub := Scheme.Hom.le_ker_comp B.subschemeι j
  obtain ⟨i,l,y,z,nz,eqs⟩ := embedded_coordinates (B.subschemeι ≫ j) d degree a x xa q atq
    F (fun t => (each t).trans sub) avoid
  refine ⟨y,z,⟨i,l,nz⟩,?_⟩
  rintro _ ⟨r,G,rfl,van⟩
  exact (eqs r G).mpr (van.trans sub)

set_option maxHeartbeats 800000 in
/-- The degree hypothesis and the given complete polarization suffice.
The three columns are independent, all homogeneous equations of the
original scheme vanish, and every infinitesimal motion of the mark
lifts to motions of the remaining two columns. -/
theorem moving_conic [IsAlgClosed k] [CharZero k]
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 5 ≤ n)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+7)) :
    letI := chartAlgebra j a
    ∃ (ρ : chart j a →ₐ[k] k) (x y z : Fin (n+7) → k)
      (p : Spec (.of k) ⟶ Y) (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a)
      (F : Fin (count n) → polyGrading k (n+6) 2),
      x a = 1 ∧ (∀ t, ρ (coordRatio j a t) = x t) ∧
      p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧
      (p.appLE (subschemeChart j a) ⊤ inside ≫ (Scheme.ΓSpecIso (.of k)).hom).hom =
        ρ.toRingHom ∧ presents k ((p ≫ j) (genericPoint (Spec (.of k)))) x ∧
      LinearIndependent k F ∧ (∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker) ∧
      Avoids a x F ∧ (∃ i l, minor a i l x y z ≠ 0) ∧ LiesOn (equations j) x y z ∧
      Moves (equations j) (coordRatio j a) ρ y z := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨F,h,ind,each,nh,away,hit⟩ := conic_open s dim j a v large comp
  let x (ρ : chart j a →ₐ[k] k) (t : Fin (n+7)) := ρ (coordRatio j a t)
  have xa (ρ) : x ρ a = 1 := (congrArg ρ (normalized_self j a)).trans (map_one _)
  have avoid (ρ : chart j a →ₐ[k] k) (hρ : ρ h ≠ 0) : Avoids a (x ρ) F := by
    intro K _ _ b pivot eqs tangent
    let τ : chart j a →ₐ[k] K := (Algebra.ofId k K).comp ρ
    have hτ : τ h ≠ 0 := fun z => hρ ((map_eq_zero_iff (algebraMap k K)
      (algebraMap k K).injective).mp z)
    exact away K τ hτ b pivot eqs tangent
  have all (ρ : chart j a →ₐ[k] k) (hρ : ρ h ≠ 0) :
      ∃ y z : Fin (n+7) → k, (∃ i l, minor a i l (x ρ) y z ≠ 0) ∧
        LiesOn (equations j) (x ρ) y z := by
    obtain ⟨p,_,_,_,_,rep,curve⟩ := hit ρ hρ
    exact of_through_conic s (sheafDual (canonicalBundle s)) j comp.1 comp.2.1.some
      a (x ρ) (xa ρ) p rep curve F each (avoid ρ hρ)
  obtain ⟨ρ,y,z,hρ,rank,onY,moves⟩ :=
    moving_parametrization a (coordRatio j a) (equations j) h nh all
  obtain ⟨p,inside,overk,cl,acts,rep,_⟩ := hit ρ hρ
  exact ⟨ρ,x ρ,y,z,p,inside,F,xa ρ,fun _ => rfl,overk,cl,acts,rep,ind,each,
    avoid ρ hρ,rank,onY,moves⟩

end FanoThreefolds.PanelE.GenusBound.Conic
