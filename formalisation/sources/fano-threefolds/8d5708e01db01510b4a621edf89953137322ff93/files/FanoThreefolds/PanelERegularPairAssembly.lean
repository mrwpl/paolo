import FanoThreefolds.PanelESectionPairSmooth
import FanoThreefolds.PanelEGenusTwoRegularTriple
import FanoThreefolds.PanelBPencilPicard

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Chow.BertiniChain (familyCut)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem nonempty_of_finiteCut_length_two {k : Type u} [Field k] {T : Scheme.{u}}
    (q : T ⟶ Spec (.of k)) [IsFinite q]
    (h : Module.finrank k (cohomologyOverField k q (SheafOfModules.unit T.ringCatSheaf) 0) = 2) :
    Nonempty T := by
  classical
  by_contra hT
  haveI : IsEmpty T := not_nonempty_iff.mp hT
  letI : Algebra k Γ(T,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra
  have hh := finrank_globalSections_eq_finsum_finrank_stalk k q
  rw [finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k q] at h
  simp only [finsum_of_isEmpty] at hh
  omega

set_option maxHeartbeats 800000 in
private theorem regularPair_of_smooth_originalPair {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A inv)))
    (w : Fin 2 → Γ(A,⊤)) (first : w 0 ≠ 0) (second : (show globalSectionsOverField k s A from w 1) ∉
      Submodule.span k {show globalSectionsOverField k s A from w 0})
    (nonempty : Nonempty (familyCut A w).subscheme)
    (smooth : Smooth ((familyCut A w).subschemeι ≫ s)) :
    let t := Stacks.SheafOfModules.sectionsOfTop A (w 0)
    IsRegularSection _ _ t ∧
    let D := zeroScheme X A (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj A
    letI := isInvertible_pullbackObj i A
    let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A (w 1))
    let C := zeroScheme D.subscheme G (z.eval (op ⊤))
    let q := C.subschemeι ≫ i ≫ s
    IsRegularSection _ _ z ∧ topologicalKrullDim C.subscheme = 1 ∧ Smooth q ∧ IsIntegral C.subscheme := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let t := Stacks.SheafOfModules.sectionsOfTop A (w 0)
  have ev : t.eval (op ⊤) = w 0 := Stacks.SheafOfModules.sectionsOfTop_eval_top A _
  have ht := ev.trans_ne first
  have reg := isRegularSection_of_eval_top_ne_zero A t ht
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A (w 1))
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let q := C.subschemeι ≫ i ≫ s
  have rz : IsRegularSection _ _ z := primitiveAnticanonical_regularSecond s dim A anti ample gen t ht
    (w 1) (by simpa only [ev] using second)
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim A ample gen t ht
  let J := zeroScheme X A (w 1)
  have cuts : C = J.comap i := by
    change zeroScheme D.subscheme G (z.eval (op ⊤)) = _
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i A (w 1)
  have sum : familyCut A w = D ⊔ J := by
    have pairSup (I : Fin 2 → X.IdealSheafData) : (⨆ i, I i) = I 0 ⊔ I 1 := by
      refine le_antisymm (iSup_le fun i => ?_) (sup_le (le_iSup I 0) (le_iSup I 1))
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
    rw [familyCut, pairSup]
    change zeroScheme X A (w 0) ⊔ J = zeroScheme X A (t.eval (op ⊤)) ⊔ J
    rw [ev]
  obtain ⟨e,triangle⟩ := FanoThreefolds.PanelB.DegreeBound.pencilBase_nestedIso D J C cuts
  haveI : Nonempty (D ⊔ J).subscheme := sum ▸ nonempty
  haveI : Nonempty C.subscheme := ⟨e.hom (Classical.choice (inferInstance : Nonempty (D ⊔ J).subscheme))⟩
  have inverse : e.inv ≫ (D ⊔ J).subschemeι = C.subschemeι ≫ i := by
    rw [← triangle,e.inv_hom_id_assoc]
  letI : Smooth ((D ⊔ J).subschemeι ≫ s) := sum ▸ smooth
  haveI : Smooth q := by
    change Smooth (C.subschemeι ≫ i ≫ s)
    rw [← Category.assoc,← inverse,Category.assoc]
    infer_instance
  have dD := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg) (d := 2) dim
  have dC := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k (i ≫ s) C
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).2 rz) (d := 1) dD
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  have one := (anticanonicalSectionCurveRanks s dim A anti ample t reg z rz).1
  letI := fixedConstants_iso q one
  letI := connectedSpace_of_isIso_globalSections k q
  exact ⟨reg,rz,dC,inferInstance,Stacks.Chow.isIntegral_of_connectedSpace_of_smooth q⟩

set_option maxHeartbeats 800000 in
/-- A supplied three-section subsystem with simultaneous finite zero scheme of
length two yields a smooth integral regular pair in the original primitive
anticanonical system. Both sections are defined over the given field. -/
theorem anticanonical_smoothIntegralPair_of_finiteTriple {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X T : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3) (A : X.Modules)
    [inv : Stacks.Ample.IsInvertibleModule X A] (anti : A ≅ sheafDual (canonicalBundle s))
    (ample : Scheme.Modules.IsAmple X A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A inv)))
    (v : Fin 3 → Γ(A,⊤)) (r : T ⟶ X) [IsClosedImmersion r]
    (cut : r.ker = familyCut A v) [IsFinite (r ≫ s)]
    (len : Module.finrank k (cohomologyOverField k (r ≫ s) (SheafOfModules.unit T.ringCatSheaf) 0) = 2) :
    ∃ (t : A.sections) (b : Γ(A,⊤)), IsRegularSection _ _ t ∧
      let D := zeroScheme X A (t.eval (op ⊤))
      let i := D.subschemeι
      let G := (Scheme.Modules.pullback i).obj A
      letI := isInvertible_pullbackObj i A
      let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let q := C.subschemeι ≫ i ≫ s
      IsRegularSection _ _ z ∧ topologicalKrullDim C.subscheme = 1 ∧ Smooth q ∧ IsIntegral C.subscheme := by
  classical
  obtain ⟨p,jets,sm⟩ := exists_originalPair_smooth s dim A ample v r cut len.le
  let z₀ : T := Classical.choice (nonempty_of_finiteCut_length_two (r ≫ s) len)
  have ind := originalPair_independent_in_sections s A v p (r z₀) (jets z₀)
  let w := originalPairSections s A v p
  have hz : r z₀ ∈ Set.range r := ⟨z₀,rfl⟩
  rw [originalPair_range_on_denominator s A v p r cut] at hz
  have ne : Nonempty (familyCut A w).subscheme := ⟨⟨r z₀,hz.1⟩⟩
  refine Exists.intro (Stacks.SheafOfModules.sectionsOfTop A (w 0)) ?_
  refine Exists.intro (w 1) ?_
  exact regularPair_of_smooth_originalPair s dim A anti ample gen w ind.1 ind.2 ne sm

end FanoThreefolds.PanelE

end
