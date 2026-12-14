import FanoThreefolds.PanelEAnticanonicalSectionCurve
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf canonicalSection')

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] noncomputable local instance integralPointMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The reduced divisor at a smooth closed point has degree one on the original
integral curve, even if other closed points are singular. -/
private theorem exists_effectiveDegreeOne (S : CohenMacaulayCurveSituation.{u})
    [IsAlgClosed S.k] [IsIntegral S.X] :
    ∃ (T : S.X.Modules) (invT : Stacks.Ample.IsInvertibleModule S.X T),
      invertibleCurveDegree S.k S.f S.dimension_one.le T = 1 ∧
      ∃ t : T.sections, IsRegularSection _ _ t := by
  letI := S.isCurve
  obtain ⟨y, _, smooth, closed⟩ :=
    exists_closedPoint_smoothAt_mem S.k S.f isOpen_univ Set.univ_nonempty
  let D := Scheme.IdealSheafData.vanishingIdeal
    (⟨{y}, closed⟩ : TopologicalSpace.Closeds S.X)
  letI : IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_vanishingIdeal_of_smoothAt S.k S.f closed smooth
  letI : IsIntegral D.subscheme := isIntegral_subscheme_vanishingIdeal closed
  letI : Stacks.Ample.IsInvertibleModule S.X (divisorSheaf D) :=
    Stacks.Divisors.isInvertible_divisorSheaf D
  refine ⟨divisorSheaf D, inferInstance, ?_, canonicalSection' D,
    Stacks.Divisors.canonicalSection_isRegular D⟩
  have deg := invertibleCurveDegree_divisorSheaf_eq_finrank_globalSections S.k S.f
    S.dimension_one.le D
  have rank := finrank_globalSections_eq_one S.k (D.subschemeι ≫ S.f)
  exact deg.trans (by exact_mod_cast rank)

/-- A monomorphism between line bundles restricts to a monomorphism between
their twists by any common ideal. No flatness of the ideal is required. -/
private theorem mono_idealTwistMap (S : CohenMacaulayCurveSituation.{u})
    (Z : S.X.IdealSheafData) {L M : S.X.Modules}
    [Stacks.Ample.IsInvertibleModule S.X L] (v : L ⟶ M) [Mono v] :
    Mono (v ▷ S.idealSheafModule Z) := by
  let i : S.idealSheafModule Z ⟶ 𝟙_ S.X.Modules := Stacks.IdealSheafSequence.divisorIdealMap Z
  have square : (v ▷ S.idealSheafModule Z) ≫ S.idealTwistι Z M =
      S.idealTwistι Z L ≫ v := by
    change (v ▷ S.idealSheafModule Z) ≫ (M ◁ i) ≫ (ρ_ M).hom =
      ((L ◁ i) ≫ (ρ_ L).hom) ≫ v
    exact (whisker_exchange_assoc v i (ρ_ M).hom).symm.trans
      ((congrArg (fun h => (L ◁ i) ≫ h) (rightUnitor_naturality v)).trans
        (Category.assoc _ _ _).symm)
  haveI : Mono (S.idealTwistι Z L ≫ v) := inferInstance
  exact mono_of_mono_fac square

private theorem idealTwist_degreeOne_step (S : CohenMacaulayCurveSituation.{u})
    [IsIntegral S.X] (Z : S.X.IdealSheafData) (dZ : topologicalKrullDim Z.subscheme ≤ 0)
    (L M : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L] [Stacks.Ample.IsInvertibleModule S.X M]
    (v : L ⟶ M) [Mono v]
    (deg : invertibleCurveDegree S.k S.f S.dimension_one.le M =
      invertibleCurveDegree S.k S.f S.dimension_one.le L + 1)
    (van : IsZero (cohomologyOverField S.k S.f (S.idealTwist Z M) 1)) :
    Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z L) 1) ≤ 1 := by
  let A := S.idealTwist Z L
  let B := S.idealTwist Z M
  let a : A ⟶ B := v ▷ S.idealSheafModule Z
  letI : Mono a := mono_idealTwistMap S Z v
  letI : A.IsCoherent := fixedTest_idealTwistCoherent S L Z
  letI : B.IsCoherent := fixedTest_idealTwistCoherent S M Z
  letI := finiteDimensional_cohomologyOverField_of_isProper S.k S.f B 0
  let E := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel a)
    (inferInstance : Mono a) (inferInstance : Epi (cokernel.π a))
  obtain ⟨_,inj,_,_,_⟩ := exists_cohomologyOverField_longExactSequence S.k S.f E
  have le := LinearMap.finrank_le_finrank_of_injective
    (f := (cohomologyOverFieldMap S.k S.f a 0).hom) inj
  letI : Subsingleton (cohomologyOverField S.k S.f B 1) := ModuleCat.subsingleton_of_isZero van
  have zero : Module.finrank S.k (cohomologyOverField S.k S.f B 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have rrL := fixedTest_twistedIdealEuler S L Z dZ
  have rrM := fixedTest_twistedIdealEuler S M Z dZ
  change eulerCharacteristic S.k S.f A = _ at rrL
  change eulerCharacteristic S.k S.f B = _ at rrM
  have χA := eulerCharacteristic_eq_sub_of_isZero S.k S.f A
    (isZero_cohomologyOverField_two_le S.k S.f S.dimension_one.le A)
  have χB := eulerCharacteristic_eq_sub_of_isZero S.k S.f B
    (isZero_cohomologyOverField_two_le S.k S.f S.dimension_one.le B)
  change Module.finrank S.k (cohomologyOverField S.k S.f A 0) ≤
    Module.finrank S.k (cohomologyOverField S.k S.f B 0) at le
  change Module.finrank S.k (cohomologyOverField S.k S.f A 1) ≤ 1
  omega

set_option maxHeartbeats 650000 in
/-- At a non-Cartier point the equality case of Stacks 0E3A excludes first
cohomology after twisting by one additional effective smooth point. -/
theorem nonCartierPoint_idealTwist_h1_le_one (S : CohenMacaulayCurveSituation.{u})
    [IsAlgClosed S.k] [IsIntegral S.X] [IsGorenstein S.X]
    (Z : S.X.IdealSheafData) (dZ : topologicalKrullDim Z.subscheme ≤ 0)
    (len : S.subschemeDegree Z = 1) (sing : ¬ IsEffectiveCartierDivisor Z)
    (L : S.X.Modules) [invL : Stacks.Ample.IsInvertibleModule S.X L]
    (degree : invertibleCurveDegree S.k S.f S.dimension_one.le L = 2*(genus S.f : ℤ)-2) :
    Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z L) 1) ≤ 1 := by
  classical
  letI := S.isCurve
  letI := connectedSpace_of_isIso_globalSections S.k S.f
  obtain ⟨T, invT, degT, t, regular⟩ := exists_effectiveDegreeOne S
  letI : Stacks.Ample.IsInvertibleModule S.X T := invT
  let L' : S.X.Modules := L ⊗ T
  let O := S.X.presheaf
  let hO := S.X.ringCatSheaf.property
  letI sL : Stacks.SheafOfModules.IsInvertible O hO L :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invL
  letI sT : Stacks.SheafOfModules.IsInvertible O hO T :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invT
  letI sM : Stacks.SheafOfModules.IsInvertible O hO L' :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf O hO L T
  letI : Stacks.Ample.IsInvertibleModule S.X L' := sM.toAlgebraicGeometry
  let v : L ⟶ L' := (ρ_ L).inv ≫ L ◁ T.unitHomEquiv.symm t
  obtain ⟨_, inject⟩ := shortExact_zeroScheme_twist_of_isRegularSection S.X T t regular L
  letI : Mono v := inject.mono_f
  have step : invertibleCurveDegree S.k S.f S.dimension_one.le L' =
      invertibleCurveDegree S.k S.f S.dimension_one.le L + 1 := by
    exact (invertibleCurveDegree_tensorSheaf_eq_add S.k S.f S.dimension_one.le L T).trans
      (congrArg (fun d : ℤ => invertibleCurveDegree S.k S.f S.dimension_one.le L + d) degT)
  apply idealTwist_degreeOne_step S Z dZ L L' v step
  by_contra notVanishing
  obtain ⟨e⟩ := S.nonempty_iso_dualizingSheaf_of_invertibleCurveDegree_eq L' Z dZ notVanishing
    (by rw [step, degree, len]; norm_num)
  let W := Stacks.Duality.dualizingSheafOverField S.f
  letI invW : Stacks.Ample.IsInvertibleModule S.X W :=
    isInvertible_dualizingSheafOverField_of_connectedSpace S.k S.f S.dimension_one
  letI : Stacks.SheafOfModules.IsInvertible O hO W :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invW
  let P := S.idealSheafModule Z
  let u : W ≅ P ⊗ L' := e.symm ≪≫ Stacks.SheafOfModules.tensorSheafBraiding O hO L' P
  have invP := Stacks.SheafOfModules.isInvertible_of_tensorSheaf_isInvertible O hO P L'
    (Stacks.SheafOfModules.isInvertible_of_iso O hO u)
  exact sing invP.toAlgebraicGeometry

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Canonical degree bounds first cohomology after imposing any one closed
point condition, including a singular point on the integral Gorenstein curve. -/
theorem canonicalDegree_pointIdeal_h1_le_one (S : CohenMacaulayCurveSituation.{u})
    [IsAlgClosed S.k] [IsIntegral S.X] [IsGorenstein S.X] (gpos : 0 < genus S.f)
    (Z : S.X.IdealSheafData) (dZ : topologicalKrullDim Z.subscheme ≤ 0)
    (len : S.subschemeDegree Z = 1) (L : S.X.Modules) [invL : Stacks.Ample.IsInvertibleModule S.X L]
    (degree : invertibleCurveDegree S.k S.f S.dimension_one.le L = 2*(genus S.f : ℤ)-2) :
    Module.finrank S.k (cohomologyOverField S.k S.f (S.idealTwist Z L) 1) ≤ 1 := by
  classical
  by_cases cartier : IsEffectiveCartierDivisor Z
  · letI := S.isCurve
    let P := S.idealSheafModule Z
    let E := S.idealTwist Z L
    letI : Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 P :=
      Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ cartier
    letI : Stacks.SheafOfModules.IsInvertible S.X.presheaf S.X.ringCatSheaf.2 L :=
      Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ invL
    letI : Stacks.Ample.IsInvertibleModule S.X E := Stacks.InvertibleBridge.isInvertible_iff.mpr
      (Stacks.SheafOfModules.isInvertible_tensorSheaf S.X.presheaf S.X.ringCatSheaf.2 L P)
    apply curveH1_le_one_of_degree S.f S.dimension_one gpos E
    letI : E.IsCoherent := fixedTest_idealTwistCoherent S L Z
    letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit S.k S.f
    have rr := fixedTest_twistedIdealEuler S L Z dZ
    change eulerCharacteristic S.k S.f E =
      invertibleCurveDegree S.k S.f S.dimension_one.le L + 1 - (genus S.f : ℤ) - S.subschemeDegree Z at rr
    rw [len,degree] at rr
    rw [invertibleCurveDegree_eq_eulerCharacteristic_sub S.k S.f S.dimension_one.le E, rr,
      eulerCharacteristic_unit_eq_one_sub_genus S.k S.f S.dimension_one.le]
    push_cast
    ring
  · exact nonCartierPoint_idealTwist_h1_le_one S Z dZ len cartier L degree

set_option maxHeartbeats 700000 in
/-- On an integral proper Gorenstein curve of positive genus over an algebraically
closed field, a line bundle of canonical degree with one first cohomology class
is generated by its actual global sections at every scheme point. -/
theorem integralCurve_canonicalDegree_generates {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] [IsGorenstein C]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] (dim : topologicalKrullDim C = 1)
    (genusPos : 0 < genus f) (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (degree : invertibleCurveDegree k f dim.le L = 2*(genus f : ℤ)-2)
    (h1 : Module.finrank k (cohomologyOverField k f L 1) = 1) :
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) := by
  classical
  let S : CohenMacaulayCurveSituation := { k := k, X := C, f := f, dimension_one := dim }
  apply generatesStalks_of_forall_isClosed_exists_mem_nonvanishingLocus f L id
  intro x hx
  let p : Spec (.of k) ⟶ C := pointOfClosedPoint f x hx
  have triangle : p ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hx
  letI : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id f p triangle
  have lengthOne : IsZeroDimensionalOfDegree (p ≫ f) 1 := by
    rw [triangle]
    exact ⟨topologicalKrullDim_zero_of_discreteTopology _, finrank_globalSections_eq_one k (𝟙 _)⟩
  obtain ⟨dZ, len⟩ := S.subschemeDegree_ker_eq_of_isZeroDimensionalOfDegree p lengthOne
  have restricted := anticanonicalCurve_restrictionSections_onto S L p.ker dZ
    (canonicalDegree_pointIdeal_h1_le_one S genusPos p.ker dZ len L degree) h1
  have onto : Function.Surjective (pullbackSectionTop p L) := by
    rw [← Scheme.Hom.toImage_imageι p]
    exact surjective_pullbackSectionTop_comp_of_isIso _ _ L
      (S.surjective_pullbackSectionTop_subschemeι p.ker L restricted)
  let T := (Scheme.Modules.pullback p).obj L
  letI : Stacks.Ample.IsInvertibleModule (Spec (.of k)) T := isInvertible_pullbackObj p L
  let z := IsLocalRing.closedPoint k
  obtain ⟨b,hb⟩ := exists_mem_nonvanishingLocus_of_subsingleton T z
  obtain ⟨a,ha⟩ := onto b
  have pb : z ∈ Stacks.Ample.nonvanishingLocus T (pullbackSectionTop p L a) := by rw [ha]; exact hb
  have atPoint := (Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff p L a z).mp pb
  refine ⟨a, ?_⟩
  change p z ∈ Stacks.Ample.nonvanishingLocus L a at atPoint
  simpa only [p, pointOfClosedPoint_apply, id_eq] using atPoint

set_option maxHeartbeats 650000 in
/-- An integral regular pair of anticanonical cuts suffices for global
generation on the original threefold. The integral curve may be singular. -/
theorem anticanonicalGeneration_of_integralSectionCurve {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ (z : G.sections), IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      topologicalKrullDim C.subscheme = 1 → IsIntegral C.subscheme →
      Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C dc integral
  let q := C.subschemeι ≫ i ≫ s
  let L := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme L := isInvertible_pullbackObj C.subschemeι G
  letI : IsIntegral C.subscheme := integral
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : IsCurve k q := (isCurve_iff k q).2 ⟨{
    toIsIntegral := integral
    toIsSeparated := IsProper.toIsSeparated (f := q)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := q)
    toQuasiCompact := ⟨fun _ _ hU => q.isProperMap.isCompact_preimage hU⟩ },dc⟩
  letI := fixedConstants_iso q (recognitionConstantRank q)
  letI : IsGorenstein D.subscheme := Stacks.Divisors.isGorenstein_subscheme_of_isRegular_of_isEffectiveCartierDivisor
    D (isRegular_of_smooth_over_field s) ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg)
  letI : IsGorenstein C.subscheme := Stacks.Divisors.isGorenstein_subscheme_of_isEffectiveCartierDivisor
    C ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).2 hz)
  obtain ⟨g, deg, _, h1⟩ := anticanonicalSectionCurveNumerics s hd H anti ample t reg z hz dc
  change genus q + 2 = Module.finrank k (globalSectionsOverField k s H) at g
  have cube := anticanonicalVolume_eq_twice_sections_sub_six s hd H anti ample
  have positive := selfIntersectionNumber_pos k s (𝟙 X) 3 hd H ample
  have gpos : 0 < genus q := by omega
  exact anticanonicalGeneration_of_sectionCurve s hd H anti ample t reg z hz
    (integralCurve_canonicalDegree_generates q dc gpos L deg h1)

end FanoThreefolds.PanelE

end
