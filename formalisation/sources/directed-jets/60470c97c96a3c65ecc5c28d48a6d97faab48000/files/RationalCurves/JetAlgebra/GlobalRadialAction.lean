import RationalCurves.JetAlgebra.MixedRadialAnnihilation
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.ModulesTensorPresentation

/-! Global coefficient multiplication into the coherent double factor
factors through the actual radial quotient. Descent uses its cokernel
universal property and right exactness of tensoring, not global lifts. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k b p i d m : ℕ)

def fullMixedCoefficientFactorMap :
    (fullJetAlgebra X C f k).part d ⊗
      ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1 ⟶
    (fullHighFamily X C f k b).coherentDoubleFactor (fullRadialFamily X C f k b) p i (d+m) :=
  (fullHighFamily X C f k b).mixedScalarAction (fullRadialFamily X C f k b) p i d m ≫
    (fullHighFamily X C f k b).mixedToDoubleFactor (fullRadialFamily X C f k b) p i (d+m)

theorem fullMixedCoefficient_relations_zero (hbk : b ≤ k) :
    (((fullRelationFamily X C f k b).power 1 d).2 ▷
      ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1) ≫
        fullMixedCoefficientFactorMap X C f k b p i d m = 0 := by
  let P := ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1
  let L := (fullRelationFamily X C f k b).power 1 d
  let ψ := (L.2 ▷ P) ≫ fullMixedCoefficientFactorMap X C f k b p i d m
  change ψ = 0
  apply tensorObj_hom_ext
  intro B s t
  change ψ.app B (tensorSections L.1 P B s t) = 0
  apply section_zero_of_locally_zero
  intro c hc
  obtain ⟨U,V,hf,hVB,hcV,a,ha,j,hj⟩ := fullSeed_unit_charts_le X C f B c hc
  refine ⟨V.1,hVB,hcV,?_⟩
  have hn := app_res' ψ hVB (tensorSections L.1 P B s t)
  change ψ.app V.1 ((L.1 ⊗ P).res hVB (tensorSections L.1 P B s t)) =
    ((fullHighFamily X C f k b).coherentDoubleFactor (fullRadialFamily X C f k b) p i (d+m)).res hVB
      (ψ.app B (tensorSections L.1 P B s t)) at hn
  rw [← hn]
  refine (congrArg (fun z => ψ.app V.1 z)
    (tensorSections_restrict L.1 P (homOfLE hVB) s t)).trans ?_
  let sV : Γ(L.1,V.1) := L.1.res hVB s
  let tV : Γ(P,V.1) := P.res hVB t
  change ψ.app V.1 (tensorSections L.1 P V.1 sV tV) = 0
  have ht : (L.2 ▷ P).app V.1 (tensorSections L.1 P V.1 sV tV) =
      tensorSections ((fullJetAlgebra X C f k).part d) P V.1 (L.2.app V.1 sV) tV := by
    rw [← tensorHom_id]
    exact tensorHom_tensorSections L.2 (𝟙 P) V.1 sV tV
  have hx : (fullRadialWeightMap X C f k b d).app V.1 (L.2.app V.1 sV) = 0 :=
    congrArg (fun φ => Hom.app φ V.1 sV) (fullRelationPower_zero X C f k b d hbk)
  have hz := fullMixedRadialKernel_annihilates X C f k V U hf ha b p i d m hbk j 1
    (by rw [hj,one_mul]) (L.2.app V.1 sV) tV hx
  exact (congrArg ((fullMixedCoefficientFactorMap X C f k b p i d m).app V.1) ht).trans hz

def fullMixedRadialAction (hbk : b ≤ k) :
    fullRadialWeightPiece C b d ⊗
      ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1 ⟶
    (fullHighFamily X C f k b).coherentDoubleFactor (fullRadialFamily X C f k b) p i (d+m) := by
  letI : Epi (fullRelationPowerComplex X C f k b d hbk).g := fullRadialWeightMap_epi X C f k b d hbk
  let h := tensorRightCokernel
    ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1
    (fullRelationPowerComplex_exact X C f k b d hbk).gIsCokernel
  exact h.desc (CokernelCofork.ofπ (fullMixedCoefficientFactorMap X C f k b p i d m)
    (fullMixedCoefficient_relations_zero X C f k b p i d m hbk))

@[reassoc]
theorem fullMixedRadialAction_comp (hbk : b ≤ k) :
    (fullRadialWeightMap X C f k b d ▷
      ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1) ≫
      fullMixedRadialAction X C f k b p i d m hbk = fullMixedCoefficientFactorMap X C f k b p i d m := by
  letI : Epi (fullRelationPowerComplex X C f k b d hbk).g := fullRadialWeightMap_epi X C f k b d hbk
  exact Cofork.IsColimit.π_desc (tensorRightCokernel
    ((fullHighFamily X C f k b).mixedPower (fullRadialFamily X C f k b) p i m).1
    (fullRelationPowerComplex_exact X C f k b d hbk).gIsCokernel)

end
end RationalCurves.JetAlgebra
