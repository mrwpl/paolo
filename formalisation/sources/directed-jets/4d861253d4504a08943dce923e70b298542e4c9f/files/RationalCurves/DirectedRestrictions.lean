import RationalCurves.DirectedEquations

/-! Vanishing of an ambient polynomial on the directed chart is
independent of the frame and is detected on any smaller nonempty
open of an integral base. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)

namespace Plot
variable {d f} {n r k : ℕ} (P : d.Plot f n r k)

def replaceParam (Q : d.Param n r k) (b : P.site.toOpens ≤ f ⁻¹ᵁ Q.patch.c.base) :
    d.Plot f n r k := ⟨P.site,Q,b,P.inhabited⟩

def shrink (A : C.AffineZariskiSite) (h : A.toOpens ≤ P.site.toOpens)
    (ha : Nonempty A.toOpens) : d.Plot f n r k :=
  ⟨A,P.param,h.trans P.inside,ha⟩

theorem change (Q : d.Param n r k) (b : P.site.toOpens ≤ f ⁻¹ᵁ Q.patch.c.base)
    (z : (Ambient.algebra (d.curveLine f) k (d.N+1)).sectionsRing P.site.toOpens) :
    P.cut z = (P.param.change Q f P.inside b) ((P.replaceParam Q b).cut z) := by
  have e := (P.param.change_spec Q f P.inside b).compat
    (Ambient.localPoly k (d.N+1) (Q.frame f) b P.site.2 z)
  rw [← Ambient.polynomial_change k (d.N+1) (P.param.frame f) P.inside P.site.2
    (Q.frame f) b _ (P.param.generator_change Q f P.inside b)] at e
  exact e.symm

theorem change_zero (Q : d.Param n r k) (b : P.site.toOpens ≤ f ⁻¹ᵁ Q.patch.c.base)
    (z : (Ambient.algebra (d.curveLine f) k (d.N+1)).sectionsRing P.site.toOpens) :
    P.cut z = 0 ↔ (P.replaceParam Q b).cut z = 0 := by
  constructor
  · intro e
    rw [(P.replaceParam Q b).change P.param P.inside z]
    exact (congrArg (Q.change P.param f b P.inside) e).trans (map_zero _)
  · intro e
    rw [P.change Q b z,e,map_zero]

theorem restrict (A : C.AffineZariskiSite) (h : A.toOpens ≤ P.site.toOpens)
    (ha : Nonempty A.toOpens)
    (z : (Ambient.algebra (d.curveLine f) k (d.N+1)).sectionsRing P.site.toOpens) :
    MvPolynomial.map (restriction h) (P.cut z) =
      (P.shrink A h ha).cut ((Ambient.algebra (d.curveLine f) k (d.N+1)).sectionsRestrictHom h z) := by
  have e := induced_natural (x := P.param.tuple) (P.param.coeffs f P.inside)
    (restriction h) (Ambient.localPoly k (d.N+1) (P.param.frame f) P.inside P.site.2 z)
  rw [P.param.coeffs_res,← Ambient.polynomial_res k (d.N+1)
    (P.param.frame f) P.inside P.site.2 A.2 h z] at e
  exact e

theorem restrict_zero [IsIntegral C] (A : C.AffineZariskiSite) (h : A.toOpens ≤ P.site.toOpens)
    (ha : Nonempty A.toOpens)
    (z : (Ambient.algebra (d.curveLine f) k (d.N+1)).sectionsRing P.site.toOpens) :
    (P.shrink A h ha).cut ((Ambient.algebra (d.curveLine f) k (d.N+1)).sectionsRestrictHom h z) = 0 ↔
      P.cut z = 0 := by
  rw [← P.restrict]
  have inj : Function.Injective (restriction h) :=
    map_injective_of_isIntegral C (homOfLE h)
  exact map_eq_zero_iff _ (MvPolynomial.map_injective (restriction h) inj)

end Plot
end
end RationalCurves.Cone.Data
