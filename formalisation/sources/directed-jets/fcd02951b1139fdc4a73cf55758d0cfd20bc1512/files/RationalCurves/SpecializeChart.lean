import RationalCurves.SpecializeFiniteType
import RationalCurves.SpecializeAffineBase
import RationalCurves.SurvivingPoint
import RationalCurves.ScalarVanishingAtPrime

/-! Specialize the actual homogeneous prime, avoiding the single
open condition and preserving its closed centre on the original
base. No choice of a root of a weighted coordinate is needed. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 4200
open Jets Ambient
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable {f : C ⟶ X}

namespace Plot
variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]

variable [IsAlgClosed K] [C.Over (Spec (CommRingCat.of K))]
    [LocallyOfFiniteType (overField K C)]
    {Z : Scheme.{u}} (j : Z ⟶ P.total) (z : Z) (hz : (j ≫ P.π) z ∈ P.site.toOpens)

abbrev coordinates := Parameters k (Fin (d.N+1)) Γ(C,P.site.toOpens)
abbrev chartRing := (algebra (d.curveLine f) k (d.N+1)).sectionsRing P.site.toOpens

def coefficientMap (β : P.coordinates →+* K) : Γ(C,P.site.toOpens) →+* K :=
  β.comp MvPolynomial.C

theorem fin_map :
    (MvPolynomial.C.comp (fieldOn K P.site.toOpens) : K →+* P.coordinates).FiniteType := by
  have h : (MvPolynomial.C : Γ(C,P.site.toOpens) →+* P.coordinates).FiniteType := by
    change (algebraMap Γ(C,P.site.toOpens) P.coordinates).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  exact h.comp (Specialize.finite P.site.2 K)

theorem specialize (w : P.chartRing) (hw : w ∉ (P.atPoint j z hz).asHomogeneousIdeal)
    (hc : IsClosed ({(j ≫ P.π) z} : Set C)) :
    ∃ β : P.coordinates →+* K, (P.coefficientMap β).comp (fieldOn K P.site.toOpens) =
        RingHom.id K ∧
      (∀ x, AffinePoint.point P.site.2 (P.coefficientMap β) x = (j ≫ P.π) z) ∧
      (∀ a ∈ (P.atPoint j z hz).asHomogeneousIdeal, β (P.ambient a) = 0) ∧
      β (P.ambient w) ≠ 0 := by
  let p := P.atPoint j z hz
  let m := Ideal.comap P.ambient.symm.toRingHom p.asHomogeneousIdeal.toIdeal
  have : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  have hm : m.IsPrime := by unfold m; infer_instance
  have hv : P.ambient w ∉ m := by
    change P.ambient.symm (P.ambient w) ∉ p.asHomogeneousIdeal
    rwa [RingEquiv.symm_apply_apply]
  obtain ⟨β,hβ,h0,hw'⟩ := Specialize.avoid _ P.fin_map m (P.ambient w) hv
  have hvan (a : P.chartRing) (ha : a ∈ p.asHomogeneousIdeal) : β (P.ambient a) = 0 := by
    apply h0
    change P.ambient.symm (P.ambient a) ∈ p.asHomogeneousIdeal
    rwa [RingEquiv.symm_apply_apply]
  refine ⟨β,hβ,Specialize.centre P.site.2 _ hz hc _ ?_,hvan,hw'⟩
  intro b hb
  have hm := hvan _ (Block.centre (P.param.frame f) P.inside (j ≫ P.ι) P.site.2 z hz b hb)
  unfold ambient at hm
  rw [local_scalar] at hm
  exact hm

end Plot
end
end RationalCurves.Cone.Data
