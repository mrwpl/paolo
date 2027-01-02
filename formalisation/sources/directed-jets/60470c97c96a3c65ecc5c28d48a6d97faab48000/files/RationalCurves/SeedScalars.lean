import RationalCurves.ChartArcPoints

/-! Both structural maps on the seed chart induce the same coefficients.
Thus the constants in a Pfaffian stay constant along relative arcs. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

namespace Data.Chart
variable {d} (P : d.Chart n r)

theorem constant_field :
    P.scalar = P.c.φ.comp (fieldOn K P.c.base) := by
  let g := π₂ d.equations ≫ d.e.emb
  have hg : g ≫ Projective.proj K d.N = π₁ d.equations ≫ overField K X := by
    unfold g π₂ π₁
    rw [Category.assoc,Category.assoc,d.e.over,Category.assoc,Limits.pullback.condition]
  have ha : P.c.domain ≤ g ⁻¹ᵁ Projective.D K P.l :=
    P.above.trans (Scheme.Hom.preimage_mono g P.standard)
  have hρ : Projective.coordRing g P.above P.standard =
      (g.appLE (Projective.D K P.l) _ ha).hom :=
    congrArg CommRingCat.Hom.hom (g.map_appLE P.above (homOfLE P.standard).op)
  have e : (Projective.proj K d.N).appLE ⊤ (Projective.D K P.l) le_top ≫
      g.appLE _ _ ha = (overField K X).appLE ⊤ P.c.base le_top ≫
      (π₁ d.equations).appLE _ _ P.c.overBase := by
    rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE,hg]
  unfold scalar
  rw [hρ]
  exact congrArg (fun t => t.hom.comp (toGlobal (R := K))) e

open Jets
variable {R : Type u} [CommRing R] (α : Γ(X,P.c.base) →+* R) {k : ℕ}
  {f : Γ(punctured d.equations,P.c.domain) →+* Trunc R (k+1)}

theorem scalar_arc (hf : P.c.BasedArc α f) :
    (lower f).comp P.scalar =
      ((reduce k).comp Polynomial.C).comp (α.comp (fieldOn K P.c.base)) := by
  rw [P.constant_field]
  apply RingHom.ext
  intro x
  simp only [lower,RingHom.comp_apply,hf.1 _,cut_reduce]

end Data.Chart
end Cone
end
end RationalCurves
