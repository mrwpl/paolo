import RationalCurves.SmoothDimension
import RationalCurves.RegularMarkedPoint
import RationalCurves.ReducedImageOpen
import RationalCurves.ScalarPolynomial
import RationalCurves.RationalCurveThrough

/-!
# Bend and break via directed jets

Version 13, theorem at lines 27–34. We use the reflexive determinant
at the generic rank of V. Only the generic point of f(C) must be regular.
The closed points in the conclusion belong to one open of the actual
integral image, and rationality and tangency are over K.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of K))] [IsIntegral X] [Smooth (overField K X)]
  {V : X.Modules} [V.IsCoherent] (i : V ⟶ Tangent.fields (overField K X)) [Mono i]
  (C : SmoothProjectiveCurve K) (f : C.carrier ⟶ X)

/-- The general-point conclusion for a saturated directed structure. -/
theorem directed_bend_and_break (hX : IsProjectiveOver K X)
    (hf : f ≫ overField K X = overField K C.carrier)
    (hn : ∃ a b, f a ≠ f b)
    (hs : (cokernel i).IsTorsionFree)
    (hreg : letI : IsIntegral C.carrier := C.isIntegral
            f (genericPoint C.carrier) ∈ Pfaffian.regular i)
    (hpos : ∃ d : ℤ, HasCurveModuleDegree
      (⟨C.carrier,overField K C.carrier⟩ : AlgebraicGeometry.Proj.SchemeOver K)
      ((Scheme.Modules.pullback f).obj (Reflexive.det V (rankAtStalk V (genericPoint X)))) d ∧
      0 < d)
    (hc : CharZero K ∨ IsIso i) :
    IsIntegral f.image ∧ ∃ U : f.image.Opens, Nonempty U ∧
      ∀ x ∈ U, IsClosed ({x} : Set f.image) → DirectedThrough i (f.imageι x) := by
  letI : IsIntegral C.carrier := C.isIntegral
  have : IsProper (overField K X) := IsProjectiveOver.isProper hX
  have : IsProper (overField K C.carrier) := IsProjectiveOver.isProper C.projective
  have : IsProper (f ≫ overField K X) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f (overField K X)
  have : JacobsonSpace C.carrier := LocallyOfFiniteType.jacobsonSpace (overField K C.carrier)
  obtain ⟨c,hc₀,hx,hr⟩ := marked_point f (genericPoint C.carrier) hreg
  obtain ⟨D,hD,hd⟩ := hpos
  rw [← hr] at hD
  have := smooth_dimension (overField K X)
  obtain ⟨d⟩ := data_exists hX i
  obtain ⟨b,A,W,hw,h⟩ :=
    d.polynomial_from_scalars C f (rankAtStalk (Omega (overField K X)) (genericPoint X))
      hc hs c hc₀ hx D hD hd hX hf hn
  apply reduced_open f (DirectedThrough i) W hw
  exact fun x hx hxr hxc => A.through_directed hc b x (h x hx hxr hxc)

end
end RationalCurves
