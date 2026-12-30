import RationalCurves.RegularPlots

/-! The restriction from the ambient tensor bundle. On each plot
its kernel is the kernel of the same substitution used to define
the quotient on the original regular locus. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)


variable {d f} {n r k : ℕ} (P Q : d.Plot f n r k)
variable [IsIntegral C] [NeZero k]

variable (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)

def restrictTensor :
    (Scheme.Modules.pullback f).obj (d.tensors k (ℓ*k.factorial)) ⟶ P.sections ℓ :=
  (Ambient.identify (M d.e) k (d.N+1) (ℓ*k.factorial) f).hom ≫ P.restriction ℓ

include hk hl in
theorem restrictTensor_onto :
    Function.Surjective ((P.restrictTensor ℓ).app Q.site.toOpens) := by
  let W := Q.site.toOpens
  intro t
  obtain ⟨s,hs⟩ := P.onto_free Q ℓ hk hl t
  obtain ⟨v,hv⟩ := (ProjectiveSections.app_bijective
    (Ambient.identify (M d.e) k (d.N+1) (ℓ*k.factorial) f).hom W).2 s
  exact ⟨v,(congrArg ((P.restriction ℓ).app W) hv).trans hs⟩

include hk hl in
theorem restrictTensor_zero
    (s : Γ((Scheme.Modules.pullback f).obj (d.tensors k (ℓ*k.factorial)),Q.site.toOpens)) :
    (P.restrictTensor ℓ).app Q.site.toOpens s = 0 ↔
      tupleMap (induced Q.param.tuple (Q.param.coeffs f Q.inside))
        (Ambient.pulledChart k (d.N+1) (ℓ*k.factorial) Q.param.patch.frame f Q.inside s).val = 0 := by
  unfold restrictTensor
  rw [Hom.comp_app, ConcreteCategory.comp_apply,P.vanish_iff Q ℓ hk hl]
  have e := Ambient.identify_coordinates k (d.N+1) (ℓ*k.factorial)
    Q.param.patch.frame f Q.inside Q.site.2 s
  rw [← e]
  exact Iff.rfl

end
end RationalCurves.Cone.Data.Plot
