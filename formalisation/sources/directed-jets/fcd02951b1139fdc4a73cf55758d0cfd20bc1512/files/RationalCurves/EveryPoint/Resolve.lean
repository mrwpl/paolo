import MiyaokaMori.AlgebraicGeometry.Blowup.BlowupsAvoidSection
import MiyaokaMori.AlgebraicGeometry.Blowup.BlowupTowerIsOver
import RationalCurves.EveryPoint.LiftMark
import RationalCurves.EveryPoint.ResolvedAgreement

/-! Resolve the map by actual point blowups, using the marked
point over the function field, not avoidance of the whole section. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {K : Type u} [Field K] [IsAlgClosed K] (B : SmoothProjectiveCurve K)
    (W : SmoothProjectiveSurface K) {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsProper (X ↘ Spec (CommRingCat.of K))]
    (s : B.carrier ⟶ W.toScheme) (f : B.carrier ⟶ X)
    (φ : W.toScheme.PartialMap X) [φ.IsOver (Spec (CommRingCat.of K))]
    (hx : s (genericPoint B.carrier) ∈ φ.domain)

theorem resolve_marked (hX : IsProjectiveOver K X)
    (hs : s ≫ W.toScheme ↘ Spec (CommRingCat.of K) = B.carrier ↘ Spec (CommRingCat.of K))
    (hm : Spec.map (s.stalkMap (genericPoint B.carrier)) ≫ φ.fromSpecStalkOfMem hx =
      genericTest B.carrier ≫ f) :
    ∃ (S : SmoothProjectiveSurface K) (β : S.toScheme ⟶ W.toScheme)
      (_ : IsBlowupTower β) (_ : IsBlowupTowerAvoiding β (φ.domain : Set W.toScheme))
      (_ : IsDominant β) (g : S.toScheme ⟶ X) (_ : g.IsOver (Spec (CommRingCat.of K)))
      (σ : B.carrier ⟶ S.toScheme), σ ≫ β = s ∧ σ ≫ g = f ∧
        genericTest S.toScheme ≫ g =
          Spec.map (Scheme.dominantFunctionFieldMap β) ≫ φ.fromFunctionField := by
  haveI : X.IsSeparated := Scheme.isSeparated_of_isProper_over_field (k := K) X
  haveI : IsProper (W.toScheme ↘ Spec (CommRingCat.of K)) :=
    IsProjectiveOver.isProper W.toSmoothProjectiveVariety.projective
  haveI : W.toScheme.IsSeparated :=
    Scheme.isSeparated_of_isProper_over_field (k := K) W.toScheme
  obtain ⟨S,β,hβ,ha,hd,g,_,hi,hg⟩ := elimination_avoiding_regular_locus W X hX
    φ.toRationalMap φ.domain φ.le_domain_toRationalMap
  have h : (β ⁻¹ᵁ φ.domain).ι ≫ g = (β ∣_ φ.domain) ≫ φ.hom := by
    exact hg.trans (congrArg ((β ∣_ φ.domain) ≫ ·) φ.toPartialMap_toRationalMap_restrict)
  haveI : IsProper (S.toScheme ↘ Spec (CommRingCat.of K)) :=
    IsProjectiveOver.isProper S.toSmoothProjectiveVariety.projective
  have he := generic_agreement β φ g h
  have hb : β ≫ W.toScheme ↘ Spec (CommRingCat.of K) = S.toScheme ↘ Spec (CommRingCat.of K) :=
    hβ.isOver.1
  have hφ : φ.hom ≫ X ↘ Spec (CommRingCat.of K) =
      φ.domain.ι ≫ W.toScheme ↘ Spec (CommRingCat.of K) :=
    Scheme.PartialMap.isOver_iff.mp ‹_›
  have hg' : g.IsOver (Spec (CommRingCat.of K)) :=
    ⟨resolution_field β φ g _ _ _ hb hφ he⟩
  obtain ⟨σ,hσ,eq⟩ := lift_mark B s f φ hx hs hm β hb hi g h
  exact ⟨S,β,hβ,ha,hd,g,hg',σ,hσ,eq,he⟩


end
end RationalCurves.EveryPoint
