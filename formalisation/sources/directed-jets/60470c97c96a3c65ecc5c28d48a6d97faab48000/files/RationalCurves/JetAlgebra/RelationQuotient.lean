import RationalCurves.JetAlgebra.RelationPresentationZero
import Mathlib.CategoryTheory.Abelian.Exact

/-! Exactness of the actual high/radial presentation and its coherent
first power. Its cokernel is the finite trivial radial weight piece.
The isomorphism follows from local section lifts, not an assumed global
splitting of the radial epimorphism. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme) (k b m : ℕ)

def fullRelationComplex (hbk : b ≤ k) : ShortComplex C.toScheme.Modules :=
  ShortComplex.mk ((fullRelationFamily X C f k b).powerGen 0 m)
    (fullRadialWeightMap X C f k b m) (fullRelationPresentation_zero X C f k b m hbk)

theorem fullRelationComplex_exact (hbk : b ≤ k) :
    (fullRelationComplex X C f k b m hbk).Exact := by
  rw [exact_iff_locally_lift_sections]
  intro B x hx c hc
  obtain ⟨U,V,hf,hVB,hcV,a,ha,j,hj⟩ := fullSeed_unit_charts_le X C f B c hc
  let xV : Γ((fullJetAlgebra X C f k).part m,V.1) :=
    ((fullJetAlgebra X C f k).part m).res hVB x
  have hz : (fullRadialWeightMap X C f k b m).app V.1 xV = 0 := by
    have hn := app_res' (fullRadialWeightMap X C f k b m) hVB x
    exact hn.trans ((congrArg ((fullRadialWeightPiece C b m).res hVB) hx).trans (map_zero _))
  obtain ⟨v,hv⟩ := fullRelationKernel_local_lift X C f U V hf ha k b m hbk j 1
    (by rw [hj,one_mul]) xV hz
  exact ⟨V.1,hVB,hcV,v,hv⟩

theorem fullRelationPower_zero (hbk : b ≤ k) :
    ((fullRelationFamily X C f k b).power 1 m).2 ≫ fullRadialWeightMap X C f k b m = 0 := by
  change image.ι ((fullRelationFamily X C f k b).powerGen 0 m) ≫ fullRadialWeightMap X C f k b m = 0
  apply (cancel_epi (factorThruImage ((fullRelationFamily X C f k b).powerGen 0 m))).1
  rw [← Category.assoc,image.fac,fullRelationPresentation_zero X C f k b m hbk,comp_zero]

def fullRelationPowerComplex (hbk : b ≤ k) : ShortComplex C.toScheme.Modules :=
  ShortComplex.mk ((fullRelationFamily X C f k b).power 1 m).2
    (fullRadialWeightMap X C f k b m) (fullRelationPower_zero X C f k b m hbk)

theorem fullRelationPowerComplex_exact (hbk : b ≤ k) :
    (fullRelationPowerComplex X C f k b m hbk).Exact := by
  rw [exact_iff_locally_lift_sections]
  intro B x hx c hc
  obtain ⟨U,V,hf,hVB,hcV,a,ha,j,hj⟩ := fullSeed_unit_charts_le X C f B c hc
  let xV : Γ((fullJetAlgebra X C f k).part m,V.1) :=
    ((fullJetAlgebra X C f k).part m).res hVB x
  have hz : (fullRadialWeightMap X C f k b m).app V.1 xV = 0 := by
    have hn := app_res' (fullRadialWeightMap X C f k b m) hVB x
    exact hn.trans ((congrArg ((fullRadialWeightPiece C b m).res hVB) hx).trans (map_zero _))
  obtain ⟨v,hv⟩ := fullRelationKernel_local_lift X C f U V hf ha k b m hbk j 1
    (by rw [hj,one_mul]) xV hz
  refine ⟨V.1,hVB,hcV,(factorThruImage ((fullRelationFamily X C f k b).powerGen 0 m)).app V.1 v,?_⟩
  have he := congrArg (fun φ => Hom.app φ V.1 v)
    (image.fac ((fullRelationFamily X C f k b).powerGen 0 m))
  exact he.trans hv

def fullRelationPowerKernelIso (hbk : b ≤ k) :
    ((fullRelationFamily X C f k b).power 1 m).1 ≅ kernel (fullRadialWeightMap X C f k b m) := by
  letI : IsIso (imageToKernel' ((fullRelationFamily X C f k b).powerGen 0 m)
      (fullRadialWeightMap X C f k b m) (fullRelationPresentation_zero X C f k b m hbk)) :=
    (fullRelationComplex_exact X C f k b m hbk).isIso_imageToKernel'
  exact asIso (imageToKernel' ((fullRelationFamily X C f k b).powerGen 0 m)
    (fullRadialWeightMap X C f k b m) (fullRelationPresentation_zero X C f k b m hbk))

def fullRelationQuotientIso (hbk : b ≤ k) :
    cokernel ((fullRelationFamily X C f k b).power 1 m).2 ≅ fullRadialWeightPiece C b m := by
  letI : Epi (fullRelationPowerComplex X C f k b m hbk).g :=
    fullRadialWeightMap_epi X C f k b m hbk
  exact (cokernelIsCokernel ((fullRelationFamily X C f k b).power 1 m).2).coconePointUniqueUpToIso
    (fullRelationPowerComplex_exact X C f k b m hbk).gIsCokernel

@[reassoc]
theorem fullRelationQuotientIso_π (hbk : b ≤ k) :
    cokernel.π ((fullRelationFamily X C f k b).power 1 m).2 ≫
      (fullRelationQuotientIso X C f k b m hbk).hom = fullRadialWeightMap X C f k b m := by
  letI : Epi (fullRelationPowerComplex X C f k b m hbk).g :=
    fullRadialWeightMap_epi X C f k b m hbk
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel ((fullRelationFamily X C f k b).power 1 m).2)
    (fullRelationPowerComplex_exact X C f k b m hbk).gIsCokernel WalkingParallelPair.one

end
end RationalCurves.JetAlgebra
