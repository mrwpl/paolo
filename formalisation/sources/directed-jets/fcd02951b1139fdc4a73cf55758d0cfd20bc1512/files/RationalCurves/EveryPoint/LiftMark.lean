import RationalCurves.EveryPoint.GenericExtension
import MiyaokaMori.AlgebraicGeometry.Morphisms.SectionLiftOverOpen

/-! Lift only the generic mark through the isomorphism locus, then
extend by properness on the smooth base. Both identities extend by
separatedness. No condition on the other points of the section. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {K : Type u} [Field K] (B : SmoothProjectiveCurve K)
    {S W X : Scheme.{u}} [S.Over (Spec (CommRingCat.of K))]
    [W.Over (Spec (CommRingCat.of K))] [IsProper (S ↘ Spec (CommRingCat.of K))]
    [W.IsSeparated] [X.IsSeparated] [IsIntegral W]
    (s : B.carrier ⟶ W) (f : B.carrier ⟶ X)
    (φ : W.PartialMap X) (hx : s (genericPoint B.carrier) ∈ φ.domain)

theorem lift_mark (hs : s ≫ W ↘ Spec (CommRingCat.of K) = B.carrier ↘ Spec (CommRingCat.of K))
    (hm : Spec.map (s.stalkMap (genericPoint B.carrier)) ≫ φ.fromSpecStalkOfMem hx =
      genericTest B.carrier ≫ f)
    (β : S ⟶ W) (hβ : β ≫ W ↘ Spec (CommRingCat.of K) = S ↘ Spec (CommRingCat.of K))
    (hiso : IsIso (β ∣_ φ.domain))
    (Ψ : S ⟶ X) (ha : (β ⁻¹ᵁ φ.domain).ι ≫ Ψ =
        (β ∣_ φ.domain) ≫ φ.hom) :
    ∃ σ : B.carrier ⟶ S, σ ≫ β = s ∧ σ ≫ Ψ = f := by
  let x := s (genericPoint B.carrier)
  let z := Spec.map (s.stalkMap (genericPoint B.carrier)) ≫
    φ.domain.fromSpecStalkOfMem x hx
  obtain ⟨a,h₁,h₂⟩ := exists_lift_of_isIso_morphismRestrict β _ hiso z
  have h₁' : a ≫ β = genericTest B.carrier ≫ s := by
    rw [h₁]
    dsimp only [z]
    rw [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have h₂' : a ≫ Ψ = genericTest B.carrier ≫ f := by
    rw [h₂ _ _ ha]
    dsimp only [z]
    rw [Category.assoc]
    exact hm
  obtain ⟨σ,hσ,_⟩ := extend_generic B a (by
    rw [← hβ,← Category.assoc,h₁',Category.assoc,hs])
  haveI := test_dominant B.carrier
  refine ⟨σ,ext_of_isDominant (genericTest B.carrier) ?_,
    ext_of_isDominant (genericTest B.carrier) ?_⟩
  · rw [← Category.assoc,hσ,h₁']
  · rw [← Category.assoc,hσ,h₂']


end
end RationalCurves.EveryPoint
