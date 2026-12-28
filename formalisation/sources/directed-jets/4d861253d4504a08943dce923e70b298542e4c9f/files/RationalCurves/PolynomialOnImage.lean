import RationalCurves.GeneralImagePoint
import RationalCurves.PolynomialAtCentre

/-! General closed points of the reduced image acquire polynomial
tuples. One open of X suffices, intersected with the image. -/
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


def Chart.Through (A : d.Chart n r) (b : ℕ) (x : X) : Prop :=
  ∃ α : Γ(X,A.c.base) →+* K,
    α.comp (fieldOn K A.c.base) = RingHom.id K ∧
    (∀ t, AffinePoint.point A.c.baseAffine α t = x) ∧
    ∃ Q, A.Solution α b Q

namespace Plot
variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]
    [IsAlgClosed K] [C.Over (Spec (CommRingCat.of K))]
    [LocallyOfFiniteType (overField K C)] [UniversallyClosed f]

open CurveDegree TopologicalSpace

theorem polynomial_open (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hR : topologicalKrullDim R.scheme = 1) (j : R.scheme ⟶ P.total)
    [Surjective (j ≫ P.π)] [IsFinite (j ≫ P.π)]
    (hn : along R hR.le (j ≫ P.ι) (d.polarization f k) < 0)
    (b : ℕ) (cut : Block.Cut (j ≫ P.ι) b) (hb : 0 < b) (hk : k = d.system.δ * b)
    (hf : f ≫ overField K X = overField K C) (hf' : ∃ a b, f a ≠ f b)
    (c : C) (hc : c ∈ P.site.toOpens) :
    ∃ W : X.Opens, (∃ a, f a ∈ W) ∧
      ∀ x ∈ W, x ∈ Set.range f → IsClosed ({x} : Set X) → P.param.patch.Through b x := by
  obtain ⟨q,I,J,U,hu,h⟩ := P.surviving R hR.le j hn
  let g := j ≫ P.π
  obtain ⟨z,hz⟩ := g.surjective c
  have ha : genericPoint R.scheme ∈ g ⁻¹ᵁ P.site.toOpens :=
    ((genericPoint_spec R.scheme).mem_open_set_iff (g ⁻¹ᵁ P.site.toOpens).isOpen).mpr
      ⟨z,trivial,show g z ∈ P.site.toOpens by rwa [hz]⟩
  obtain ⟨W,hw,hh⟩ := image_open hR g f hf' (U ⊓ g ⁻¹ᵁ P.site.toOpens) ⟨hu,ha⟩
  refine ⟨W,hw,?_⟩
  rintro _ hx ⟨a,rfl⟩ hc'
  obtain ⟨y,hy,rfl,hcl⟩ := hh a hx hc'
  exact P.at_centre j y hy.2 b cut hb hk q I J hf hcl (h y hy.1 hy.2)

end Plot
end
end RationalCurves.Cone.Data
