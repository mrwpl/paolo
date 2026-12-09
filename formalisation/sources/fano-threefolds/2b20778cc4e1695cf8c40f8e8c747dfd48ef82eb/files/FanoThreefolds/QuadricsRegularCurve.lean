import FanoThreefolds.QuadricsNumerics
import FanoThreefolds.RecognitionSectionsIntersection
import FanoThreefolds.QuadricsImageCutEuler
import FanoThreefolds.RecognitionSectionsCurve
import FanoThreefolds.QuadricsCurves

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance quadricsCurveRestrictionMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

/-- When the structure sheaf has scalar constants and vanishing first
cohomology, restriction to a regular member is onto and loses exactly
one section. This applies to a possibly singular intermediate member. -/
theorem restriction_to_regular_member {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (t : L.sections)
    (ht : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t)
    (one : Module.finrank k (cohomologyOverField k p (SheafOfModules.unit Y.ringCatSheaf) 0) = 1)
    (van : Subsingleton (cohomologyOverField k p (SheafOfModules.unit Y.ringCatSheaf) 1)) :
    let i := (zeroScheme Y L (t.eval (op ⊤))).subschemeι
    Function.Surjective (pullbackGlobalSections i L) ∧
      Module.finrank k (globalSectionsOverField k (i ≫ p) ((Scheme.Modules.pullback i).obj L)) + 1 =
      Module.finrank k (globalSectionsOverField k p L) := by
  intro i
  let O := SheafOfModules.unit Y.ringCatSheaf
  let G := (Scheme.Modules.pullback i).obj L
  let T := (Scheme.Modules.pushforward i).obj G
  let f : O ⟶ L := L.unitHomEquiv.symm t
  let g : L ⟶ T := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L
  obtain ⟨w, seq⟩ := shortExact_zeroScheme_of_isRegularSection Y L t ht
  obtain ⟨δ, hinj, hex, hδ, _⟩ := exists_cohomologyOverField_longExactSequence k p seq
  let f₀ : cohomologyOverField k p O 0 →ₗ[k] cohomologyOverField k p L 0 :=
    (cohomologyOverFieldMap k p f 0).hom
  let g₀ : cohomologyOverField k p L 0 →ₗ[k] cohomologyOverField k p T 0 :=
    (cohomologyOverFieldMap k p g 0).hom
  have onto : Function.Surjective g₀ := fun y => (hδ 0 y).mp (van.elim _ _)
  refine ⟨?_, ?_⟩
  · rw [pullbackGlobalSections_eq_unit]
    exact (surjective_cohomologyOverFieldMap_zero_iff k p g).mp onto
  · letI : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p L
    letI := finiteDimensional_cohomologyOverField_of_isProper k p L 0
    have ker : LinearMap.ker g₀ = LinearMap.range f₀ := LinearMap.exact_iff.mp (hex 0)
    have inj : Function.Injective f₀ := hinj
    have dim := g₀.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, ker, LinearMap.finrank_range_of_inj inj, one] at dim
    rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField,
      finrank_cohomologyOverField_pushforward_of_isClosedImmersion]
    exact dim

set_option maxHeartbeats 900000 in
/-- Every section of the polarization on a regular intersection of two
members lifts to the original threefold; its section rank is the actual cube. -/
theorem quadricsRegularPairRestriction {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H)) (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let i := (zeroScheme X H (t.eval (op ⊤))).subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule _ G := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection _ _ z →
      let j := (zeroScheme _ G (z.eval (op ⊤))).subschemeι
      Function.Surjective ((pullbackGlobalSections j G) ∘ pullbackGlobalSections i H) ∧
      (Module.finrank k (globalSectionsOverField k (j ≫ i ≫ s)
        ((Scheme.Modules.pullback j).obj G)) : ℤ) = selfIntersectionNumber k s (𝟙 X) 3 hd.le H := by
  intro i G
  let p := i ≫ s
  letI : IsProper p := inferInstanceAs (IsProper ((zeroScheme X H (t.eval (op ⊤))).subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule _ G := isInvertible_pullbackObj i H
  intro z hz j
  have one := recognitionConstantRank s
  have v := recognitionStructureCohomology s hd H ample square 1 (by decide)
  obtain ⟨sur₁, rank₁⟩ := restriction_to_regular_member s H t reg one v
  obtain ⟨one', v'⟩ := recognitionMemberStructureLow s hd H ample square t reg
  obtain ⟨sur₂, rank₂⟩ := restriction_to_regular_member p G z hz one' v'
  have count := indexTwoSectionCount s hd H ample square
  refine ⟨sur₂.comp sur₁, ?_⟩
  change Module.finrank k (globalSectionsOverField k p G) + 1 = _ at rank₁
  change Module.finrank k (globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj G)) + 1 =
    Module.finrank k (globalSectionsOverField k p G) at rank₂
  change (Module.finrank k (globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj G)) : ℤ) =
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H
  omega

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleAddIso tensorPowModuleZeroIso)
universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance curveCutMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

private noncomputable abbrev cutChi {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (n : ℤ) : ℤ := @eulerCharacteristic k _ Y p _ (tensorPowModule Y L n)
      (AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p _)

private noncomputable def powerSucc {Y : Scheme.{u}} (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (n : ℤ) :
    tensorPowModule Y L (n-1) ⊗ L ≅ tensorPowModule Y L n :=
  whiskerLeftIso _ (tensorPowModuleOneIso Y L).symm ≪≫ tensorPowModuleAddIso Y L (n-1) 1 ≪≫
    eqToIso (congrArg (tensorPowModule Y L) (sub_add_cancel n 1))

/-- Three consequences of the same Cartier sequence for successive twists:
Euler difference, propagation of vanishing, and preservation of
degree-zero cohomology when the two neighbouring kernel groups vanish. -/
private theorem cutTwistCohomology {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (t : L.sections) (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t) (n : ℤ) :
    let D := zeroScheme Y L (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj L
    letI := isInvertible_pullbackObj i L
    let A := tensorPowModule Y L (n-1)
    let B := tensorPowModule Y L n
    let C := tensorPowModule D.subscheme G n
    cutChi (i ≫ p) G n = cutChi p L n - cutChi p L (n-1) ∧
    (∀ q, Subsingleton (cohomologyOverField k p B q) →
      Subsingleton (cohomologyOverField k p A (q+1)) →
      Subsingleton (cohomologyOverField k (i ≫ p) C q)) ∧
    (Subsingleton (cohomologyOverField k p A 0) → Subsingleton (cohomologyOverField k p A 1) →
      Module.finrank k (cohomologyOverField k (i ≫ p) C 0) =
        Module.finrank k (cohomologyOverField k p B 0)) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i L
  let A := tensorPowModule Y L (n-1)
  let B := tensorPowModule Y L n
  let C := tensorPowModule D.subscheme G n
  let e : A ⊗ L ≅ B := powerSucc L n
  let b := Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso i L n
  letI : IsProper (i ≫ p) := inferInstanceAs (IsProper (D.subschemeι ≫ p))
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  letI : A.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p _
  letI : B.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p _
  letI : C.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) _
  letI : Stacks.Ample.IsInvertibleModule D.subscheme ((Scheme.Modules.pullback i).obj B) :=
    isInvertible_pullbackObj i B
  letI : ((Scheme.Modules.pullback i).obj B).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) _
  refine ⟨(eulerCharacteristic_eq_of_iso k (i ≫ p) b).symm.trans
    (quadrics_regularCut_euler p L t reg D rfl A B e), ?_⟩
  obtain ⟨w, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection Y L t reg A
  let S := ShortComplex.mk _ _ w
  let mapToCut := (Scheme.Modules.pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso e ≪≫ b)
  let f : A ⟶ B := S.f ≫ e.hom
  let g : B ⟶ (Scheme.Modules.pushforward i).obj C := e.inv ≫ S.g ≫ mapToCut.hom
  have fg : f ≫ g = 0 := by
    change (S.f ≫ e.hom) ≫ e.inv ≫ S.g ≫ mapToCut.hom = 0
    rw [Category.assoc, e.hom_inv_id_assoc, ← Category.assoc, S.zero, Limits.zero_comp]
  have ex : (ShortComplex.mk f g fg).ShortExact := ShortComplex.shortExact_of_iso (S₁ := S)
    (ShortComplex.isoMk (Iso.refl _) e mapToCut (by simp [f]) (by simp [g])) seq
  obtain ⟨δ, _, exact₁, exact₂, _⟩ := exists_cohomologyOverField_longExactSequence k p ex
  have sur (q : ℕ) (zero : Subsingleton (cohomologyOverField k p A (q+1))) :
      Function.Surjective (cohomologyOverFieldMap k p g q).hom :=
    fun y => (exact₂ q y).mp (zero.elim _ _)
  constructor
  · intro q van vnext
    apply (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i p C q).toLinearEquiv.toEquiv.subsingleton_congr.mpr
    refine ⟨fun a b => ?_⟩
    obtain ⟨x,rfl⟩ := sur q vnext a
    obtain ⟨y,rfl⟩ := sur q vnext b
    exact congrArg (cohomologyOverFieldMap k p g q).hom (van.elim _ _)
  · intro v₀ v₁
    have bij : Function.Bijective (cohomologyOverFieldMap k p g 0).hom := by
      refine ⟨(injective_iff_map_eq_zero _).mpr ?_, sur 0 v₁⟩
      intro x hx
      obtain ⟨a,rfl⟩ := (exact₁ 0 x).mp hx
      rw [v₀.elim a 0, map_zero]
    exact (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i p C 0).trans
      (LinearEquiv.ofBijective _ bij).finrank_eq.symm

/-- A regular pair of sections on an index-two threefold cuts out an
actual genus-one curve with scalar constants and polarization degree (H^3). -/
theorem quadricsRegularSectionCurve {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H)) (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let q := j ≫ i ≫ s
      let N := (Scheme.Modules.pullback j).obj G
      letI := isInvertible_pullbackObj j G
      ∃ dim : topologicalKrullDim C.subscheme = 1,
        Module.finrank k (cohomologyOverField k q (SheafOfModules.unit C.subscheme.ringCatSheaf) 0) = 1 ∧
        genus q = 1 ∧ invertibleCurveDegree k q dim.le N = selfIntersectionNumber k s (𝟙 X) 3 hd.le H := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz C j q N
  let p := i ≫ s
  let O := SheafOfModules.unit C.subscheme.ringCatSheaf
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj j G
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ p))
  letI : LocallyOfFiniteType p := (inferInstance : IsProper p).toLocallyOfFiniteType
  letI : LocallyOfFiniteType q := (inferInstance : IsProper q).toLocallyOfFiniteType
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg
  letI : Stacks.Divisors.IsEffectiveCartierDivisor C :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).mpr hz
  have dimD := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k s (𝟙 X) 2 hd.le D
  have dimC := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p (𝟙 D.subscheme) 1 dimD C
  have first (n : ℤ) := cutTwistCohomology s H t reg n
  have second (n : ℤ) := cutTwistCohomology p G z hz n
  have neg (m : ℕ) (hm : 0 < m) (a : ℕ) (ha : a ≠ 3) :=
    recognitionNegativeCohomology s hd (tensorPowModule X H (m : ℤ))
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m hm
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample))
      (recognitionInversePowerIsoDual H m).some a ha
  have vD (a : ℕ) (ha : a ≤ 1) :
      Subsingleton (cohomologyOverField k p (tensorPowModule D.subscheme G (-1)) a) :=
    (first (-1)).2.1 a (neg 1 (by decide) a (by omega)) (neg 2 (by decide) (a+1) (by omega))
  have rank0 : Module.finrank k (cohomologyOverField k q O 0) = 1 :=
    (finrank_cohomologyOverField_eq_of_iso k q (tensorPowModuleZeroIso C.subscheme N) 0).symm.trans
      (((second 0).2.2 (vD 0 (by decide)) (vD 1 (by decide))).trans
        ((finrank_cohomologyOverField_eq_of_iso k p (tensorPowModuleZeroIso D.subscheme G) 0).trans
          (recognitionMemberStructureLow s hd H ample square t reg).1))
  let d := selfIntersectionNumber k s (𝟙 X) 3 hd.le H
  have values (n : ℤ) : 6 * cutChi s H n = d*n*(n+1)*(n+2) + 6*(n+1) :=
    indexTwoEulerPolynomial s hd H ample square n
  have curve (n : ℤ) : cutChi q N n = d*n := by
    have eqC : cutChi q N n = cutChi p G n - cutChi p G (n-1) := (second n).1
    rw [eqC, (first n).1, (first (n-1)).1]
    apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
    linear_combination values n - 2 * values (n-1) + values (n-1-1)
  letI : O.IsCoherent := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k q
  letI : N.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k q N
  letI (n : ℤ) : (tensorPowModule C.subscheme N n).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k q _
  have χO : eulerCharacteristic k q O = 0 :=
    (eulerCharacteristic_eq_of_iso k q (tensorPowModuleZeroIso C.subscheme N)).symm.trans
      ((curve 0).trans (mul_zero _))
  have χN : eulerCharacteristic k q N = d :=
    (eulerCharacteristic_eq_of_iso k q (tensorPowModuleOneIso C.subscheme N)).symm.trans
      ((curve 1).trans (mul_one _))
  have tr := eulerCharacteristic_eq_sub_of_isZero k q O fun n hn =>
    isZero_cohomologyOverField_of_topologicalKrullDim_le' k q O (d := 1) dimC (by omega)
  have rank1 : Module.finrank k (cohomologyOverField k q O 1) = 1 := by omega
  have dim : topologicalKrullDim C.subscheme = 1 := by
    apply le_antisymm dimC
    by_contra! hl
    letI := ModuleCat.subsingleton_of_isZero
      (isZero_cohomologyOverField_of_topologicalKrullDim_le' k q O (d := 0) (dim_le_zero_of_lt_one hl) (by decide : 0 < 1))
    have := Module.finrank_zero_of_subsingleton (R := k) (M := cohomologyOverField k q O 1)
    omega
  refine ⟨dim, rank0, (structureSheafCohomologyIsoCohomologyOverField k q 1).toLinearEquiv.finrank_eq.trans rank1, ?_⟩
  rw [invertibleCurveDegree_eq_eulerCharacteristic_sub k q dim.le N]
  exact (congrArg₂ (· - ·) χN χO).trans (sub_zero d)

end FanoThreefolds

end
