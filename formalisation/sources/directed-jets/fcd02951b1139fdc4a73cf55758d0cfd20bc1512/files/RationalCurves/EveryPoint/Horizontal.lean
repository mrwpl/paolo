import RationalCurves.EveryPoint.PlotCharacter

/-! One generic solution on the horizontal curve, before any
specialisation of the marked point. -/

open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
set_option backward.isDefEq.respectTransparency false

theorem atGeneric_appLE {B Y X : Scheme.{u}} [IsIntegral B]
    (g : B ⟶ Y) (f : Y ⟶ X) {U : Y.Opens} {A : X.Opens}
    (h : U ≤ f ⁻¹ᵁ A) (hz : g (genericPoint B) ∈ U) :
    (atGeneric g U hz).comp (f.appLE A U h).hom =
    atGeneric (g ≫ f) A (show (g ≫ f) (genericPoint B) ∈ A from h hz) := by
  apply RingHom.ext
  intro a
  let W := g ⁻¹ᵁ U
  have e : W ≤ (g ≫ f) ⁻¹ᵁ A := fun _ ht => h ht
  have hh : f.appLE A U h ≫ g.app U = (g ≫ f).appLE A W e := by
    have e' := g.appLE_comp_appLE f A U W h (le_refl W)
    have ha : g.appLE U W (le_refl W) = g.app U := by
      change g.app U ≫ B.presheaf.map (𝟙 _) = _
      rw [B.presheaf.map_id,Category.comp_id]
    rw [ha] at e'
    exact e'
  change B.presheaf.germ W _ hz ((f.appLE A U h ≫ g.app U) a) = _
  rw [hh,Scheme.Hom.appLE,CommRingCat.comp_apply,B.presheaf.germ_res_apply]
  rfl

end RationalCurves.EveryPoint

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4200
open Jets Ambient
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable {f : C ⟶ X}

namespace Plot.Extension
open EveryPoint
variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]


open CurveDegree

theorem generic_solution (R : AlgebraicGeometry.Proj.SchemeOver K)
    [IsIntegral R.scheme] [IsNoetherian R.scheme] [IsProper R.toBase]
    (hR : topologicalKrullDim R.scheme = 1) (j : R.scheme ⟶ P.total)
    [IsClosedImmersion j] [Surjective (j ≫ P.π)]
    (hn : along R hR.le (j ≫ P.ι) (d.polarization f k) < 0)
    (b : ℕ) (cut : Block.Cut (j ≫ P.ι) b) (hb : 0 < b) (hk : k = d.system.δ * b)
    (c : C) (hc : c ∈ P.site.toOpens) :
    let A := P.param.patch
    let g := j ≫ P.π
    ∃ h : (g ≫ f) (genericPoint R.scheme) ∈ A.c.base,
      ∃ (L : Type u) (_ : Field L) (ι : R.scheme.functionField →+* L),
        ι.Finite ∧
        let α := ι.comp (atGeneric (g ≫ f) A.c.base h)
        ∃ Q, A.ExtendedSolution (α.comp (fieldOn K A.c.base)) α b Q := by
  intro A g
  obtain ⟨q,I,J,U,hu,h⟩ := P.surviving R hR.le j hn
  obtain ⟨z,hz⟩ := g.surjective c
  have ha : genericPoint R.scheme ∈ g ⁻¹ᵁ P.site.toOpens :=
    ((genericPoint_spec R.scheme).mem_open_set_iff (g ⁻¹ᵁ P.site.toOpens).isOpen).mpr
      ⟨z,trivial,show g z ∈ P.site.toOpens by rwa [hz]⟩
  obtain ⟨L,hL,ι,β,hι,hβ,hv,hm⟩ := finite_lift P j ha _ (h _ hu ha)
  have hm' : (g ≫ f) (genericPoint R.scheme) ∈ A.c.base := P.inside ha
  refine ⟨hm',L,hL,ι,hι,?_⟩
  have eq : readBase P β = ι.comp (atGeneric (g ≫ f) A.c.base hm') := by
    unfold readBase Param.coeffs
    rw [hβ,RingHom.comp_assoc,atGeneric_appLE]
  dsimp only
  rw [← eq]
  exact solution P j _ ha b cut hb hk q I J β _ rfl hv hm

end Plot.Extension
end
end RationalCurves.Cone.Data
