import RationalCurves.FibreEquation
import RationalCurves.DensityOfSections
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.SectionRestrictionSequenceMono
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.ModulesCoevaluation

/-! The equation of the fibre is injective on the integral total
space. It is enough to test this away from the fibre. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
universe u
namespace RationalCurves.Fibre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {Y C : Scheme.{u}}

open MiyaokaMori.DualPullback

theorem test {A B : Y.Modules} (φ : A ⟶ B) {U : Y.Opens}
    {a : Γ(A,U)} {b : Γ(B,U)} (ha : IsFrame A U a) (hb : IsFrame B U b)
    (v : Γ(A,U)) (e : φ.app U v = b) : Function.Injective (φ.app U) := by
  have eq (s : Γ(A,U)) : ha.coord le_rfl s • b = ha.coord le_rfl v • φ.app U s := by
    rw [← e,← Scheme.Modules.Hom.app_smul,← Scheme.Modules.Hom.app_smul]
    apply congrArg (φ.app U)
    apply (ha.coordEquiv le_rfl).injective
    change ha.coord le_rfl _ = ha.coord le_rfl _
    rw [ha.coord_smul,ha.coord_smul,mul_comm]
  intro s t he
  apply (ha.coordEquiv le_rfl).injective
  apply (hb _ le_rfl).injective
  rw [B.res_self]
  exact (eq s).trans ((congrArg (ha.coord le_rfl v • ·) he).trans (eq t).symm)

variable (p : Y ⟶ C) (c : C) (M : Y.Modules)

theorem off_surj {U : C.Opens} (v : Γ(Point.I c,U))
    (hv : (Point.incl c).app U v = (1 : Γ(C,U))) {A : Y.Opens} (h : A ≤ p ⁻¹ᵁ U) :
    Function.Surjective ((mult p c M).app A) := by
  intro s
  refine ⟨moduleTensorSection s ((J p c).res h (unitSec p _ v)),?_⟩
  rw [pure, Pfaffian.res_apply,eval,hv,map_one]
  change restriction (X := Y) h 1 • s = s
  rw [map_one,one_smul]

variable [IsIntegral Y] [Surjective p] [(Point.I c).IsLineBundle] [M.IsLineBundle]

theorem injective (hc : IsClosed ({c} : Set C)) (hne : ∃ y : C, y ≠ c) : Mono (mult p c M) := by
  let E := moduleTensor M (J p c)
  have : E.IsLineBundle := inferInstanceAs (Scheme.Modules.tensor M (J p c)).IsLineBundle
  apply SectionRestrictionSequenceAux.mono_of_injective_app
  intro W
  by_cases hw : W = ⊥
  · subst W
    have := subsingleton_sections_bot E
    exact Function.injective_of_subsingleton _
  obtain ⟨y,hy⟩ := hne
  obtain ⟨U,hU,v,hv⟩ := Point.off c hc hy
  obtain ⟨z,rfl⟩ := p.surjective y
  have hw' : (W : Set Y).Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun he => hw (SetLike.coe_injective he))
  obtain ⟨t,ht⟩ := nonempty_preirreducible_inter W.isOpen (p ⁻¹ᵁ U).isOpen hw' ⟨z,hU⟩
  obtain ⟨A,ha,htA,a,hA⟩ := exists_frame_le E (show t ∈ W ⊓ p ⁻¹ᵁ U from ht)
  obtain ⟨B,hb,htB,b,hB⟩ := exists_frame_le M htA
  obtain ⟨u,hu⟩ := off_surj p c M v hv (hb.trans (ha.trans inf_le_right)) b
  let h : B ≤ W := hb.trans (ha.trans inf_le_left)
  intro s s' he
  apply DirectImage.line_injective E h ⟨⟨t,htB⟩⟩
  apply test (mult p c M) (hA.restrict hb) hB u hu
  rw [Pfaffian.res_apply, Pfaffian.res_apply,he]

end
end RationalCurves.Fibre
