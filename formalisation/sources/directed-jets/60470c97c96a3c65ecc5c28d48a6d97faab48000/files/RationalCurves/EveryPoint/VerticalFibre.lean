import RationalCurves.EveryPoint.BaseUniformizer
import RationalCurves.EveryPoint.CurveDVR
import RationalCurves.EveryPoint.Specialize
import RationalCurves.EveryPoint.VerticalGeneric

/-! Tangency on any smooth rational component in any special fibre.
This is the characteristic-zero step only. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open Data.Chart

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    {S : SmoothProjectiveSurface K} {B : SmoothProjectiveCurve K}
    {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
    [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}
    (A : d.Chart n r)
    (p : S.toScheme ⟶ B.carrier) [IsDominant p]
    (g : S.toScheme ⟶ X)
    (hp : p ≫ overField K B.carrier = overField K S.toScheme)
    (hg : g ≫ overField K X = overField K S.toScheme)

include hp hg in
theorem on_component {α : Γ(X,A.c.base) →+* B.carrier.functionField}
    (Q : Fin (d.N+1) → Polynomial B.carrier.functionField)
    (hQ : A.ExtendedSolution (constantsAt K B.carrier) α b Q)
    (hpt : A.PolynomialPoint p Q (genericTest S.toScheme ≫ g))
    (C : IntegralCurve K S.toScheme) (hC : C.IsSmoothRational)
    (hc : IsClosed ({p (C.ι (genericPoint C.carrier))} : Set B.carrier))
    {U : X.Opens} (hu : IsAffineOpen U)
    (hx : (C.ι ≫ g) (genericPoint C.carrier) ∈ U) :
    letI := (constantsAt K C.carrier).toAlgebra
    ∀ D : Derivation K C.carrier.functionField C.carrier.functionField,
      Kills i (atGeneric (C.ι ≫ g) U hx) D := by
  let x := C.ι (genericPoint C.carrier)
  have hx' : g x ∈ U := hx
  have hη : g (genericPoint S.toScheme) ∈ U :=
    (genericPoint_specializes x).mem_open (g ⁻¹ᵁ U).2 hx'
  haveI : IsDiscreteValuationRing (S.toScheme.presheaf.stalk x) := curve_stalk S C
  letI := (constantsAt K C.carrier).toAlgebra
  letI := (constantsAt K B.carrier).toAlgebra
  letI := (constantsAt K S.toScheme).toAlgebra
  letI := (stalkK K x).toAlgebra
  letI := (C.ι.stalkMap (genericPoint C.carrier)).hom.toAlgebra
  have : Smooth (overField K S.toScheme) := S.toSmoothProjectiveVariety.smooth
  have : Smooth (overField K C.carrier) := C.isSmoothOver_of_isSmoothRational hC
  have : Algebra.FormallySmooth K C.carrier.functionField :=
    stalk_smooth (K := K) (genericPoint C.carrier)
  have : Algebra.FormallySmooth K (S.toScheme.presheaf.stalk x) :=
    stalk_smooth (K := K) x
  have : IsScalarTower K (S.toScheme.presheaf.stalk x) S.toScheme.functionField :=
    IsScalarTower.of_algebraMap_eq' (stalk_into_constants (K := K) x).symm
  let a := valueAt g x U hx'
  have ha : a.comp (fieldOn K U) = stalkK K x := valueAt_K g x U hx' hg
  let q := (C.ι.stalkMap (genericPoint C.carrier)).hom
  have he : q.comp a = atGeneric (C.ι ≫ g) U hx := valueAt_special C.ι g U hx
  have hq : q.comp (stalkK K x) = constantsAt K C.carrier := by
    rw [← ha,← RingHom.comp_assoc,he]
    exact atGeneric_field _ (by rw [Category.assoc,hg]; rfl) _ _
  have : IsScalarTower K (S.toScheme.presheaf.stalk x) C.carrier.functionField :=
    IsScalarTower.of_algebraMap_eq' hq.symm
  obtain ⟨z,s,hz,hs,h₀,h₁⟩ := base_parameter B p x hc
  intro D
  rw [← he]
  apply specialize_forms (R := ↑(S.toScheme.presheaf.stalk x))
    (C.ι.stalkMap_surjective _) (Scheme.dominantFunctionFieldMap p).hom
    (base_constants p hp) (curve_trdeg B) z hz s hs h₀ h₁ hu a ha _ D
  intro d' hd
  rw [show (algebraMap _ S.toScheme.functionField).comp a = _ from valueAt_generic g x U hx' hη]
  exact vertical_generic p A g hg hp Q hQ hpt rfl d' hd hu hη

end EveryPoint
end
end RationalCurves
