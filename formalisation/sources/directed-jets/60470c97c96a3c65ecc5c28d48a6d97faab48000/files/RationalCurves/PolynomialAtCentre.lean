import RationalCurves.GeometricPolynomial

/-! The chart point comes from the prescribed closed point over K. -/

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

variable {Z : Scheme.{u}} (j : Z ⟶ P.total) (z : Z) (hz : (j ≫ P.π) z ∈ P.site.toOpens)
    (b : ℕ) (cut : Block.Cut (j ≫ P.ι) b) (hb : 0 < b) (hk : k = d.system.δ * b)
    (q : Fin k) (I J : Fin (Block.size q) → Fin (d.N+1))

include cut hb hk in
theorem at_centre (hf : f ≫ overField K X = overField K C)
    (hc : IsClosed ({(j ≫ P.π) z} : Set C))
    (hm : P.test q I J ∉ (P.atPoint j z hz).asHomogeneousIdeal) :
    ∃ α : Γ(X,P.param.patch.c.base) →+* K,
      α.comp (fieldOn K P.param.patch.c.base) = RingHom.id K ∧
      (∀ t, AffinePoint.point P.param.patch.c.baseAffine α t = f ((j ≫ P.π) z)) ∧
      ∃ Q, P.param.patch.Solution α b Q := by
  obtain ⟨β,hβ,hc',hv,hm'⟩ := P.specialize j z hz _ hm hc
  have he : (P.readBase β).comp (fieldOn K P.param.patch.c.base) = RingHom.id K := by
    unfold readBase Param.coeffs
    rw [RingHom.comp_assoc,scalar_pull hf P.inside]
    exact hβ
  refine ⟨_,he,?_,P.solution j z hz b cut hb hk q I J β he hv hm'⟩
  intro t
  have ha : AffinePoint.point P.site.2 (P.coefficientMap β) ≫ f =
      AffinePoint.point P.param.patch.c.baseAffine (P.readBase β) :=
    AffinePoint.along _ f _ P.inside _
  rw [← ha,Scheme.Hom.comp_apply,hc']

end Plot
end
end RationalCurves.Cone.Data
