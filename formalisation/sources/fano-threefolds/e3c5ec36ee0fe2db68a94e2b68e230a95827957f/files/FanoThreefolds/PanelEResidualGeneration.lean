import FanoThreefolds.PanelEResidualIntersection
import FanoThreefolds.PanelEIntegralCurveCanonical

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible ModuleCat.hasDerivedCategory
  _root_.SheafOfModules.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[instance_reducible] noncomputable local instance (S : Scheme.{u}) : MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem cutSquare {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProper s] (d : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (t : A.sections) (reg : IsRegularSection _ _ t) :
    let S := zeroScheme X A (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    ∀ ds : topologicalKrullDim S.subscheme = 2,
      selfIntersectionNumber k (S.subschemeι ≫ s) (𝟙 S.subscheme) 2 ds.le G =
        selfIntersectionNumber k s (𝟙 X) 3 d.le A := by
  intro S G
  letI : Stacks.Ample.IsInvertibleModule S.subscheme G := isInvertible_pullbackObj S.subschemeι A
  intro ds
  letI : Stacks.Divisors.IsEffectiveCartierDivisor S :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 d.le
    (fun _ => A) S ds.le ((Scheme.Modules.pullbackId X).app A ≪≫ invertibleSheafIsoZeroSchemeOfIsRegularSection A t reg)
  simp only [Category.comp_id] at cut
  exact ((PanelG.RegularCut.intersectionNumber_restricted_source s S.subschemeι 2 ds.le (fun _ => A)).symm.trans cut.symm)

-- Reuse the existing regular-member restriction and H¹ computation as one kernel declaration.
local elab "regularMemberRestriction%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEAnticanonical `FanoThreefolds.PanelE.firstAnticanonicalRestriction)

/-- The restricted anticanonical polarization has square twice its section
dimension minus four, and its surface has vanishing irregularity. The first
Cartier member need not be smooth. -/
theorem anticanonicalMember_square_and_irregularity {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (amp : Scheme.Modules.IsAmple X A)
    (t : A.sections) (reg : IsRegularSection _ _ t) :
    let S := zeroScheme X A (t.eval (op ⊤))
    let p := S.subschemeι ≫ s
    let G := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    ∀ dS : topologicalKrullDim S.subscheme = 2,
      selfIntersectionNumber k p (𝟙 S.subscheme) 2 dS.le G =
        2 * (Module.finrank k (globalSectionsOverField k p G) : ℤ) - 4 ∧
      Subsingleton (cohomologyOverField k p (SheafOfModules.unit S.subscheme.ringCatSheaf) 1) := by
  intro S p G
  letI : Stacks.Ample.IsInvertibleModule S.subscheme G := isInvertible_pullbackObj S.subschemeι A
  intro dS
  letI : IsProper p := properCutProjection s S
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : Stacks.Divisors.IsEffectiveCartierDivisor S :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  obtain ⟨_,rank,van⟩ := regularMemberRestriction% s d A anti amp t reg
  change Module.finrank k (globalSectionsOverField k p G) + 1 =
    Module.finrank k (globalSectionsOverField k s A) at rank
  refine ⟨?_,van⟩
  refine (cutSquare s d A t reg dS).trans ((anticanonicalVolume_eq_twice_sections_sub_six s d A anti amp).trans ?_)
  change 2 * (Module.finrank k (globalSectionsOverField k s A) : ℤ) - 6 =
    2 * (Module.finrank k (globalSectionsOverField k p G) : ℤ) - 4
  omega

/-- Suppose the restricted anticanonical system factors through an effective fixed
Cartier divisor. If the complete residual system has an integral member, the fixed
divisor is empty and the original anticanonical sheaf is generated at every stalk.
There is no disjointness or smoothness hypothesis on the residual curve. -/
theorem anticanonicalGeneration_of_integralResidualMember {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (amp : Scheme.Modules.IsAmple X A)
    (t : A.sections) (reg : IsRegularSection _ _ t) :
    let S := zeroScheme X A (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    ∀ [IsIntegral S.subscheme] (B : S.subscheme.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B]
      (M : S.subscheme.Modules) [Stacks.Ample.IsInvertibleModule S.subscheme M]
      (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G), fixedCompleteBaseIdeal G ≤ B →
      ∀ a : Γ(M,⊤), a ≠ 0 → IsIntegral (zeroScheme S.subscheme M a).subscheme →
        B = ⊤ ∧ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) := by
  intro S G
  letI : Stacks.Ample.IsInvertibleModule S.subscheme G := isInvertible_pullbackObj S.subschemeι A
  intro intS B effB M invM e base a nonzero intC
  let p := S.subschemeι ≫ s
  letI : IsProper p := properCutProjection s S
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI effS : Stacks.Divisors.IsEffectiveCartierDivisor S :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  have ds := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s S effS (d := 2) d
  have ampleG : Scheme.Modules.IsAmple S.subscheme G := isAmple_pullback_of_isFinite S.subschemeι A amp
  obtain ⟨sqG,van⟩ := anticanonicalMember_square_and_irregularity s d A anti amp t reg ds
  have bij := fixedResidual_sections_bijective M G B base e
  let f := fixedResidualMultiply M B ≫ e.hom
  let linear : globalSectionsOverField k p M →ₗ[k] globalSectionsOverField k p G :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation S.subscheme.ringCatSheaf (op (⊤ : S.subscheme.Opens))).map f)).hom
  have rank := (LinearEquiv.ofBijective linear bij).finrank_eq
  let z := Stacks.SheafOfModules.sectionsOfTop M a
  have za : z.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M a
  have rz := isRegularSection_of_eval_top_ne_zero M z (za.trans_ne nonzero)
  let C := zeroScheme S.subscheme M (z.eval (op ⊤))
  have ideals : C = zeroScheme S.subscheme M a := congrArg (zeroScheme S.subscheme M) za
  letI : IsIntegral C.subscheme := ideals ▸ intC
  letI effC : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection S.subscheme M z).2 rz
  have dc := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k p C effC (d := 1) ds
  letI : IsProper (C.subschemeι ≫ p) := properCutProjection p C
  let norm := (anticanonicalMember_dualizingComplex s d A anti t reg).some
  have sqM := residualMember_selfIntersection p ds norm van M z rz dc (recognitionConstantRank (C.subschemeι ≫ p))
  have sq : selfIntersectionNumber k p (𝟙 S.subscheme) 2 ds.le M =
      selfIntersectionNumber k p (𝟙 S.subscheme) 2 ds.le G := by
    rw [sqM, sqG, rank]
  have pos := selfIntersectionNumber_pos k p (𝟙 S.subscheme) 2 ds G ampleG
  have nef := integralMember_nonnegative_on_curves p ds M z rz (sq.symm ▸ pos.le) (inferInstance : IsIntegral C.subscheme) dc
  have empty : B = ⊤ := by
    by_contra ne
    have nonempty : (B.support : Set S.subscheme).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h =>
      ne ((Scheme.IdealSheafData.support_eq_bot_iff B).mp (SetLike.coe_injective h))
    exact (ne_of_lt (residual_square_lt_of_effective_difference p ds G M ampleG B nonempty e nef)) sq
  let b := f.app ⊤ a
  have nb : b ≠ 0 := fun h => nonzero (bij.injective (h.trans (f.app ⊤).hom.map_zero.symm))
  let w := Stacks.SheafOfModules.sectionsOfTop G b
  have wb : w.eval (op ⊤) = b := Stacks.SheafOfModules.sectionsOfTop_eval_top G b
  have same : zeroScheme S.subscheme G (w.eval (op ⊤)) = C := by
    rw [wb, show zeroScheme S.subscheme G b = _ from fixedResidual_zeroScheme_mul M G B e a nonzero,
      empty, Scheme.IdealSheafData.top_mul, ideals]
  refine ⟨empty, anticanonicalGeneration_of_integralSectionCurve s d A anti amp t reg w
    (isRegularSection_of_eval_top_ne_zero G w (wb.trans_ne nb)) ?_ ?_⟩
  · exact same ▸ dc
  · exact same ▸ (inferInstance : IsIntegral C.subscheme)
end FanoThreefolds.PanelE
