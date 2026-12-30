import RationalCurves.DirectedPushQuotient

/-! Check the restriction and its kernel on every good affine,
including the actual sections on the closure, over the given base. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
open Jets Cone Cone.Data Cone.Data.Plot
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)


variable {d f} {n r k : ℕ} (P Q : d.Plot f n r k)
variable [IsIntegral C] [NeZero k]

variable (ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ)

include hk hl in
theorem restriction_on_plot :
    let S := Scheme.weightedSymAlgebra
      (fun _ : Fin k =>
        copies ((Scheme.Modules.pullback f).obj (Cone.M d.e)) (d.N+1))
    let m := ℓ*k.factorial
    let G := MvPolynomial.weightedHomogeneousSubmodule Γ(C,Q.site.toOpens)
      (fun t : Fin k × Fin (r+1) => t.1.val + 1)
    Function.Bijective (P.readFree Q ℓ :
      Γ((Scheme.Modules.pullback P.ι).obj (Scheme.relativeProj.twist S (m : ℤ)),
        P.π ⁻¹ᵁ Q.site.toOpens) → Γ(Proj.twist G (m : ℤ),⊤)) ∧
    Function.Surjective ((P.restriction ℓ).app Q.site.toOpens) ∧
    ∀ s : Γ(S.part m,Q.site.toOpens),
      (P.restriction ℓ).app Q.site.toOpens s = 0 ↔
        Q.cut (S.ofPiece Q.site.toOpens m s) = 0 :=
  ⟨P.readFree_bijective Q ℓ hk hl,P.onto_free Q ℓ hk hl,P.vanish_iff Q ℓ hk hl⟩

#check @restriction_on_plot
#check @Cone.Data.Plot.read_eval
#check @Cone.Data.Plot.same_kernel
#print axioms restriction_on_plot
#print axioms OnChart.frame_bijective
#print axioms OnChart.invert
#print axioms OnChart.adj
#print axioms OnChart.unit
#print axioms OnChart.on_top
#print axioms OnChart.open_top
#print axioms OnChart.across
#print axioms OnChart.toChart
#print axioms OnChart.read
#print axioms OnChart.read_unit
#print axioms OnChart.read_bijective
#print axioms OnChart.baseOpen
#print axioms OnChart.value
#print axioms OnChart.cutTwist
#print axioms OnChart.cut_value
#print axioms Cone.Data.Plot.graded
#print axioms Cone.Data.Plot.source
#print axioms Cone.Data.Plot.restriction
#print axioms Cone.Data.Plot.base
#print axioms Cone.Data.Plot.domain
#print axioms Cone.Data.Plot.chart_full
#print axioms Cone.Data.Plot.toFree
#print axioms Cone.Data.Plot.readFree
#print axioms Cone.Data.Plot.substitute
#print axioms Cone.Data.Plot.substitute_onto
#print axioms Cone.Data.Plot.read_eval
#print axioms Cone.Data.Plot.covers_free
#print axioms Cone.Data.Plot.free_frame
#print axioms Cone.Data.Plot.free_twist_iso
#print axioms Cone.Data.Plot.readFree_bijective
#print axioms Cone.Data.Plot.onto_free
#print axioms Cone.Data.Plot.vanish_iff
#print axioms Cone.Data.Plot.same_kernel

end
end RationalCurves
