import FanoThreefolds.PanelEResidualSingleTieOriginalBase
import FanoThreefolds.PanelEPointCentreGeometry
import FanoThreefolds.PanelEResidualProperCentreVariety

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MMP.Mori

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

/-- The sectionless restriction on the winning component factors through a proper curve.
Both the projection to `X` and its structure map commute with this factorization. -/
theorem singleTie_component_stein_curve
    {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Scheme.{u}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (s : X ⟶ Spec (.of k)) [IsProper s] (p : Y ⟶ X) [QuasiCompact (p ≫ s)] {f : W ⟶ Y}
    {K D : Divisor Y} {Δ : QDivisor Y} {n l : ℕ} {a c : ℚ}
    {F : Fin l → MMP.Mori.PrimeDivisor W} {aj pj : Fin l → ℚ} {rj : Fin l → ℕ} {j : Fin l}
    (tie : IsBasepointFreeTieBreaker (p ≫ s) n K Δ D a 1 f F aj pj rj j c)
    [projective : AlgebraicGeometry.IsProjectiveVariety k ((F j).idealSheaf.subschemeι ≫ f ≫ p ≫ s)]
    [IsLocallyNoetherian (F j).idealSheaf.subscheme] [IsNormal (F j).idealSheaf.subscheme]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (ample : Scheme.Modules.IsAmple X A)
    [Stacks.Ample.IsInvertibleModule Y D.divisorialSheaf]
    (base : fixedCompleteBaseIdeal D.divisorialSheaf = (fixedCompleteBaseIdeal A).comap p)
    (small : topologicalKrullDim (fixedCompleteBaseIdeal A).subscheme ≤ 1)
    (U : Divisor (F j).idealSheaf.subscheme)
    (eU : U.divisorialSheaf ≅ (Scheme.Modules.pullback ((F j).idealSheaf.subschemeι ≫ f ≫ p)).obj A)
    (zero : Subsingleton Γ(U.divisorialSheaf, ⊤)) :
    ∃ (C : Scheme.{u}) (h : (F j).idealSheaf.subscheme ⟶ C) (b : C ⟶ X),
      h ≫ b = (F j).idealSheaf.subschemeι ≫ f ≫ p ∧
      h ≫ b ≫ s = (F j).idealSheaf.subschemeι ≫ f ≫ p ≫ s ∧
      ∃ (_ : IsIntegral C) (_ : IsGorenstein C) (_ : IsProper (b ≫ s))
        (_ : topologicalKrullDim C = 1),
        let L := (Scheme.Modules.pullback b).obj A
        letI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback b.toLRSHom.toShHom A
        AlgebraicGeometry.IsCurve k (b ≫ s) ∧ IsIso h.c ∧ Scheme.Modules.IsAmple C L ∧
        Nonempty (U.divisorialSheaf ≅ (Scheme.Modules.pullback h).obj L) ∧
        Subsingleton Γ((Scheme.Modules.pullback h).obj L, ⊤) ∧
        ¬ IsZero (Hgroup (F j).idealSheaf.subscheme.ringCatSheaf ⊤ 1 ((Scheme.Modules.pullback h).obj
          (Stacks.Duality.dualizingSheafOverField (b ≫ s)))) := by
  let r := (F j).idealSheaf.subschemeι ≫ f ≫ p
  have assoc : r ≫ s = (F j).idealSheaf.subschemeι ≫ f ≫ p ≫ s := by
    simp only [r, Category.assoc]
  letI : AlgebraicGeometry.IsVariety k (r ≫ s) := assoc.symm ▸ projective.toIsVariety
  letI : IsProper (r ≫ s) := assoc.symm ▸ isProper_of_isProjectiveMorphism _ projective.isProjective
  have inside := singleTie_component_original_base tie p A base
  have van : Subsingleton Γ((Scheme.Modules.pullback r).obj A, ⊤) :=
    (sectionsLinearEquivOfIso eU ⊤).toEquiv.subsingleton_congr.mp zero
  obtain ⟨C, h, b, triangle, integral, gorenstein, proper, dimC, stein, amp, none, nz⟩ :=
    sectionlessCentre_projects_through_SteinCurve s r A ample (fixedCompleteBaseIdeal A) small inside van
  have toField : h ≫ b ≫ s = (F j).idealSheaf.subschemeι ≫ f ≫ p ≫ s :=
    (Category.assoc h b s).symm.trans ((congrArg (· ≫ s) triangle).trans assoc)
  have curve : AlgebraicGeometry.IsCurve k (b ≫ s) :=
    { toIsVariety := isVariety_of_integral_proper (b ≫ s) integral proper
      topologicalKrullDim_eq_one := dimC }
  let fromStein := (Scheme.Modules.pullbackComp h b).app A ≪≫ (Scheme.Modules.pullbackCongr triangle).app A
  exact ⟨C, h, b, triangle, toField, integral, gorenstein, proper, dimC, curve, stein, amp,
    ⟨eU ≪≫ fromStein.symm⟩, none, nz⟩

end FanoThreefolds.PanelE
