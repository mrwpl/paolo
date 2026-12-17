import FanoThreefolds.PanelEPrimitiveSectionTests
import FanoThreefolds.PanelEImageGeometry
import FanoThreefolds.QuadricsRegularCurve

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Duality (dualizingSheafOverField)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X C : Scheme.{u}}

/-- On an integral proper scheme a regular member loses at most one
section. Equality forces all its sections of the restricted bundle to lift. -/
theorem regular_member_rank [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let i := (zeroScheme X H (t.eval (op ⊤))).subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    let a := Module.finrank k (globalSectionsOverField k s H)
    let b := Module.finrank k (globalSectionsOverField k (i ≫ s) G)
    a ≤ b + 1 ∧ (a = b + 1 → Function.Surjective (pullbackGlobalSections i H)) := by
  intro i G a b
  let O := SheafOfModules.unit X.ringCatSheaf
  let T := (Scheme.Modules.pushforward i).obj G
  let f : O ⟶ H := H.unitHomEquiv.symm t
  let g : H ⟶ T := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app H
  obtain ⟨_,seq⟩ := shortExact_zeroScheme_of_isRegularSection X H t reg
  obtain ⟨_,inj,ex,_,_⟩ := exists_cohomologyOverField_longExactSequence k s seq
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : Stacks.Ample.IsInvertibleModule _ G := isInvertible_pullbackObj i H
  letI : H.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s H
  letI : G.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (i ≫ s) G
  letI : T.IsCoherent := isCoherent_pushforward_of_isClosedImmersion i G
  letI := finiteDimensional_cohomologyOverField_of_isProper k s H 0
  letI := finiteDimensional_cohomologyOverField_of_isProper k s T 0
  let u : cohomologyOverField k s O 0 →ₗ[k] cohomologyOverField k s H 0 :=
    (cohomologyOverFieldMap k s f 0).hom
  let v : cohomologyOverField k s H 0 →ₗ[k] cohomologyOverField k s T 0 :=
    (cohomologyOverFieldMap k s g 0).hom
  have ker : LinearMap.ker v = LinearMap.range u := LinearMap.exact_iff.mp (ex 0)
  have hi : Function.Injective u := inj
  have dim := v.finrank_range_add_finrank_ker
  have one : Module.finrank k (cohomologyOverField k s O 0) = 1 := recognitionConstantRank s
  rw [ker,LinearMap.finrank_range_of_inj hi,one] at dim
  have ra : a = Module.finrank k (cohomologyOverField k s H 0) := finrank_globalSectionsOverField k s H
  have rb : b = Module.finrank k (cohomologyOverField k s T 0) :=
    (finrank_globalSectionsOverField k (i ≫ s) G).trans
      (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i s G 0)
  have bound := Submodule.finrank_le (LinearMap.range v)
  refine ⟨by omega,fun h => ?_⟩
  have full : LinearMap.range v = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  rw [pullbackGlobalSections_eq_unit]
  exact (surjective_cohomologyOverFieldMap_zero_iff k s g).mp (LinearMap.range_eq_top.mp full)

private theorem dualizing_rank [IsIntegral C] (s : C ⟶ Spec (.of k)) [IsProper s]
    (d : topologicalKrullDim C = 1) (L : C.Modules) [il : Stacks.Ample.IsInvertibleModule C L]
    (can : L ≅ dualizingSheafOverField s) {n : ℕ}
    (deg : invertibleCurveDegree k s d.le L = 2 * (n : ℤ)) :
    Module.finrank k (globalSectionsOverField k s L) = n + 1 := by
  letI : IsCurve k s := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI := fixedConstants_iso s (recognitionConstantRank s)
  let W := dualizingSheafOverField s
  letI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ il
  letI hW : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 W :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ can
  letI : Stacks.Ample.IsInvertibleModule C W := hW.toAlgebraicGeometry
  have rank : Module.finrank k (globalSectionsOverField k s L) = genus s :=
    (finrank_globalSectionsOverField k s L).trans
      ((finrank_cohomologyOverField_eq_of_iso k s can 0).trans
        (Stacks.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField s d.le))
  have degree : invertibleCurveDegree k s d.le L = 2 * (genus s : ℤ) - 2 :=
    (invertibleCurveDegree_eq_of_iso k s d.le can).trans
      (invertibleCurveDegree_dualizingSheafOverField_of_isInvertible k s d.le)
  omega

set_option maxHeartbeats 500000 in
/-- Two regular cuts compute the degree of the polarization on their
integral intersection even when the ambient line bundle is only generated. -/
theorem pair_degree [IsIntegral X] (s : X ⟶ Spec (.of k)) [IsProper s]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (t : H.sections) (rt : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    IsIntegral D.subscheme → ∀ (z : G.sections), IsRegularSection _ _ z →
      let B := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := B.subschemeι
      let q := j ≫ i ≫ s
      letI : IsProper q := properPairCutProjection s D B
      let N := (Scheme.Modules.pullback j).obj G
      letI := isInvertible_pullbackObj j G
      IsIntegral B.subscheme → ∀ d : topologicalKrullDim B.subscheme = 1,
        invertibleCurveDegree k q d.le N = selfIntersectionNumber k s (𝟙 X) 3 dx.le H := by
  intro D i G intD z rz B j q N intB d
  letI := intD
  letI := intB
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι D
  letI : IsClosedImmersion j := IsClosedImmersion.instSubschemeι B
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  letI : IsProper q := properPairCutProjection s D B
  letI : Stacks.Ample.IsInvertibleModule B.subscheme N := isInvertible_pullbackObj j G
  letI eff : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 rt
  have dd := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D eff (d := 2) dx
  have cutD := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 dx.le
    (fun _ => H) D dd.le (((Scheme.Modules.pullbackId X).app H) ≪≫
      invertibleSheafIsoZeroSchemeOfIsRegularSection H t rt)
  have first : selfIntersectionNumber k s (𝟙 X) 3 dx.le H =
      intersectionNumber k s i 2 dd.le (fun _ => H) := by
    change intersectionNumber k s (𝟙 X) (2 + 1) dx.le (fun _ => H) =
      intersectionNumber k s D.subschemeι 2 dd.le (fun _ => H)
    simpa only [Category.comp_id] using cutD
  letI : Stacks.Divisors.IsEffectiveCartierDivisor B :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).2 rz
  have cutB := intersectionNumber_eq_of_isEffectiveCartierDivisor k s i 1 dd.le (fun _ => H)
    B d.le (invertibleSheafIsoZeroSchemeOfIsRegularSection G z rz)
  let M := (Scheme.Modules.pullback (j ≫ i)).obj H
  letI : Stacks.Ample.IsInvertibleModule B.subscheme M := isInvertible_pullbackObj _ _
  have base (p₁ p₂ : B.subscheme ⟶ Spec (.of k)) [IsProper p₁] [IsProper p₂] (e : p₁ = p₂) :
      invertibleCurveDegree k p₁ d.le M = invertibleCurveDegree k p₂ d.le M := by
    cases e
    rfl
  calc
    invertibleCurveDegree k q d.le N = invertibleCurveDegree k q d.le M :=
      invertibleCurveDegree_eq_of_iso k q d.le ((Scheme.Modules.pullbackComp j i).app H)
    _ = invertibleCurveDegree k ((j ≫ i) ≫ s) d.le M :=
      base q ((j ≫ i) ≫ s) (Category.assoc j i s).symm
    _ = intersectionNumber k s (j ≫ i) 1 d.le (fun _ => H) :=
      (intersectionNumber_one_eq_invertibleCurveDegree k s (j ≫ i) d.le H).symm
    _ = _ := cutB.symm.trans first.symm

set_option maxHeartbeats 600000 in
/-- Equality in the two section bounds gives canonical completeness on
the actual curve. No vanishing on the threefold blowup is required. -/
theorem canonical_pair_restriction (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) {n : ℕ}
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dx.le H = 2 * (n : ℤ))
    (rank : n + 3 ≤ Module.finrank k (globalSectionsOverField k s H))
    (t : H.sections) (rt : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    IsIntegral D.subscheme → ∀ (z : G.sections), IsRegularSection _ _ z →
      let B := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := B.subschemeι
      let q := j ≫ i ≫ s
      IsIntegral B.subscheme → topologicalKrullDim B.subscheme = 1 →
        Nonempty ((Scheme.Modules.pullback (j ≫ i)).obj H ≅ dualizingSheafOverField q) ∧
        Function.Surjective (pullbackSectionTop (j ≫ i) H) ∧
        Module.finrank k (globalSectionsOverField k s H) = n + 3 := by
  intro D i G intD z rz B j q intB d
  letI : IsIntegral X := v.toIsVariety.toIsIntegral
  letI := intD
  letI := intB
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι D
  letI : IsClosedImmersion j := IsClosedImmersion.instSubschemeι B
  letI : IsProper q := properPairCutProjection s D B
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let L := (Scheme.Modules.pullback j).obj G
  letI : Stacks.Ample.IsInvertibleModule B.subscheme L := isInvertible_pullbackObj j G
  obtain ⟨can⟩ := anticanonicalPairDualizing s dx H anti t rt z rz
  have degree : invertibleCurveDegree k q d.le L = 2 * (n : ℤ) :=
    (pair_degree s dx H t rt intD z rz intB d).trans vol
  have count := dualizing_rank q d L can.symm degree
  obtain ⟨l₁,r₁⟩ := regular_member_rank s H t rt
  obtain ⟨l₂,r₂⟩ := regular_member_rank (i ≫ s) G z rz
  let a := Module.finrank k (globalSectionsOverField k s H)
  let b := Module.finrank k (globalSectionsOverField k (i ≫ s) G)
  let c := Module.finrank k (globalSectionsOverField k q L)
  change n + 3 ≤ a at rank
  change c = n + 1 at count
  change a ≤ b + 1 at l₁
  change b ≤ c + 1 at l₂
  have first := r₁ (show a = b + 1 by omega)
  have second := r₂ (show b = c + 1 by omega)
  exact ⟨⟨((Scheme.Modules.pullbackComp j i).app H).symm ≪≫ can.symm⟩,
    recognitionCompositeRestrictionSurjective i j H (second.comp first),show a = n + 3 by omega⟩

end FanoThreefolds.PanelE.GenusBound.Point
