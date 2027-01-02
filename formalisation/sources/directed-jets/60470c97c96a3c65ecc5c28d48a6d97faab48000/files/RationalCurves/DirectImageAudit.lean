import RationalCurves.DensityOfSections

/-! Independent type check. The stalkwise statement uses the real
module structure over the local ring at each point. The local
freeness lemma still needs the large-degree quotient. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
open Cone Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3400
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)

variable {d f} {n r k : ℕ} [IsIntegral C] [NeZero k] (P : d.Plot f n r k)
  (ℓ : ℕ) (hl : 0 < ℓ)

include hl in
theorem stalk_checked (x : C) :
    let N := (pushforward (P.ι ≫ (d.projective f k).hom)).obj
      ((Scheme.Modules.pullback P.ι).obj
        (Scheme.relativeProj.twist
          (Scheme.weightedSymAlgebra (Ambient.blocks ((Scheme.Modules.pullback f).obj (M d.e))
            k (d.N+1))) ((ℓ * k.factorial : ℕ) : ℤ)))
    Module.IsTorsionFree (C.presheaf.stalk x) (N.stalk x) :=
  P.torsion_free ℓ hl x

include hl in
theorem density_checked {A B : C.Opens} (h : B ≤ A) (x : C) (hx : x ∈ B)
    (s t : Γ(P.twistY ℓ,P.π ⁻¹ᵁ A))
    (he : (P.twistY ℓ).res (Scheme.Hom.preimage_mono P.π h) s =
          (P.twistY ℓ).res (Scheme.Hom.preimage_mono P.π h) t) : s = t :=
  P.detect ℓ hl h ⟨x,hx⟩ he

#check @stalk_checked
#check @density_checked
#check @Cone.Data.Plot.free_of_cover
#print axioms stalk_checked
#print axioms density_checked
#print axioms DirectImage.line_cancel
#print axioms DirectImage.no_torsion
#print axioms DirectImage.line_push
#print axioms Cone.Data.Plot.twistY
#print axioms Cone.Data.Plot.twistY_line
#print axioms Cone.Data.Plot.sections
#print axioms Cone.Data.Plot.torsion_free
#print axioms Cone.Data.Plot.qc
#print axioms Cone.Data.Plot.coherent_of_cover
#print axioms Cone.Data.Plot.free_of_cover
#print axioms DirectImage.line_injective
#print axioms Cone.Data.Plot.detect
end
end RationalCurves
