import FanoThreefolds.RecognitionSectionsMember
import StacksFrontier.AlgebraicGeometry.Divisors.ConormalZeroScheme
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoComplete

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleOneIso tensorPowModuleAddIso tensorPowModuleZeroIso)

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance recognitionSectionsIntersectionMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
  (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
  [IsAlgClosed k] [CharZero k] (ample : Scheme.Modules.IsAmple X H)
  (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)

include hd ample square in
/-- A fundamental Cartier member has one-dimensional global functions and vanishing
first structure-sheaf cohomology, including when the member is singular or nonreduced. -/
theorem recognitionMemberStructureLow (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let O := SheafOfModules.unit D.subscheme.ringCatSheaf
    Module.finrank k (cohomologyOverField k (D.subschemeι ≫ s) O 0) = 1 ∧
      Subsingleton (cohomologyOverField k (D.subschemeι ≫ s) O 1) := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let O := SheafOfModules.unit X.ringCatSheaf
  let OD := SheafOfModules.unit D.subscheme.ringCatSheaf
  let M := tensorPowModule X H (-1)
  let one := tensorPowModuleOneIso X H
  let unit := tensorPowModuleZeroIso X H
  let eMH : M ⊗ H ≅ O := whiskerLeftIso M one.symm ≪≫ tensorPowModuleAddIso X H (-1) 1 ≪≫ unit
  let eHM : H ⊗ M ≅ O := whiskerRightIso one.symm M ≪≫ tensorPowModuleAddIso X H 1 (-1) ≪≫ unit
  let eM := Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf
    X.presheaf X.ringCatSheaf.2 H M eHM
  have hv := recognitionNegativeCohomology s hd H
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample) eM
  let g := Scheme.Modules.unitToPushforwardUnit i
  have seq := shortExact_tensorSection_unitToPushforwardUnit X H t M eMH reg
  obtain ⟨δ, _, exact₁, exact₂, _⟩ := exists_cohomologyOverField_longExactSequence k s seq
  have sur (q : ℕ) (hq : q + 1 ≠ 3) :
      Function.Surjective (cohomologyOverFieldMap k s g q).hom :=
    fun y => (exact₂ q y).mp ((hv (q + 1) hq).elim _ _)
  have inj : Function.Injective (cohomologyOverFieldMap k s g 0).hom := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (exact₁ 0 x).mp hx
    rw [(hv 0 (by decide)).elim y 0]
    exact map_zero _
  constructor
  · exact (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i s OD 0).trans
      ((LinearEquiv.ofBijective (cohomologyOverFieldMap k s g 0).hom
        ⟨inj, sur 0 (by decide)⟩).finrank_eq.symm.trans (recognitionConstantRank s))
  · apply (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i s OD 1).toLinearEquiv.toEquiv.subsingleton_congr.mpr
    refine ⟨fun a b => ?_⟩
    obtain ⟨c, rfl⟩ := sur 1 (by decide) a
    obtain ⟨d, rfl⟩ := sur 1 (by decide) b
    exact congrArg (cohomologyOverFieldMap k s g 1).hom
      ((recognitionStructureCohomology s hd H ample square 1 (by decide)).elim c d)

include hd ample square cube in
/-- For a regular second section on a fundamental Cartier member, every section of the
polarization on the scheme-theoretic intersection lifts from the threefold. The actual
space of these sections over the original field has dimension three. -/
theorem recognitionFundamentalIntersectionRestriction (t : H.sections)
    (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z →
      let E := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := E.subschemeι
      Stacks.Divisors.IsEffectiveCartierDivisor E ∧
        Function.Surjective ((pullbackGlobalSections j G) ∘ (pullbackGlobalSections i H)) ∧
        Module.finrank k (globalSectionsOverField k (j ≫ i ≫ s)
          ((Scheme.Modules.pullback j).obj G)) = 3 := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  change ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z → _
  intro z hz
  let E := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := E.subschemeι
  let p := i ≫ s
  let OD := SheafOfModules.unit D.subscheme.ringCatSheaf
  let L := (Scheme.Modules.pullback j).obj G
  let g : G ⟶ (Scheme.Modules.pushforward j).obj L :=
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app G
  obtain ⟨reg, _, lift₁, dim₁⟩ := recognitionFundamentalMemberRestriction s hd H ample square cube t ht
  obtain ⟨hdim, hvan⟩ := recognitionMemberStructureLow s hd H ample square t reg
  obtain ⟨hfg, seq⟩ := shortExact_zeroScheme_of_isRegularSection D.subscheme G z hz
  obtain ⟨δ, hinj, hex, hδ, _⟩ := exists_cohomologyOverField_longExactSequence k p seq
  have surj : Function.Surjective (cohomologyOverFieldMap k p g 0).hom :=
    fun y => (hδ 0 y).mp (hvan.elim _ _)
  have lift₂ : Function.Surjective (pullbackGlobalSections j G) := by
    rw [pullbackGlobalSections_eq_unit]
    exact (surjective_cohomologyOverFieldMap_zero_iff k p g).mp surj
  refine ⟨(isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).mpr hz,
    lift₂.comp lift₁, ?_⟩
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  letI : G.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p G
  letI := finiteDimensional_cohomologyOverField_of_isProper k p G 0
  let f₀ : cohomologyOverField k p OD 0 →ₗ[k] cohomologyOverField k p G 0 :=
    (cohomologyOverFieldMap k p (G.unitHomEquiv.symm z) 0).hom
  let g₀ : cohomologyOverField k p G 0 →ₗ[k]
      cohomologyOverField k p ((Scheme.Modules.pushforward j).obj L) 0 :=
    (cohomologyOverFieldMap k p g 0).hom
  have hf : Function.Injective f₀ := hinj
  have hg : Function.Surjective g₀ := surj
  have hker : LinearMap.ker g₀ = LinearMap.range f₀ := LinearMap.exact_iff.mp (hex 0)
  have hsum := g₀.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, hker, LinearMap.finrank_range_of_inj hf] at hsum
  change Module.finrank k (cohomologyOverField k p OD 0) = 1 at hdim
  change Module.finrank k (globalSectionsOverField k p G) = 4 at dim₁
  have dimG := (finrank_globalSectionsOverField k p G).symm.trans dim₁
  change Module.finrank k (cohomologyOverField k p ((Scheme.Modules.pushforward j).obj L) 0) +
    Module.finrank k (cohomologyOverField k p OD 0) = Module.finrank k (cohomologyOverField k p G 0) at hsum
  exact (finrank_globalSectionsOverField k (j ≫ p) L).trans
    ((finrank_cohomologyOverField_pushforward_of_isClosedImmersion k j p L 0).trans (by omega))

/-- Surjectivity of successive geometric restriction maps gives surjectivity for the
composite immersion in the convention used for separation of length-two schemes. -/
theorem recognitionCompositeRestrictionSurjective {A B C : Scheme.{u}}
    (i : B ⟶ A) (j : C ⟶ B) (L : A.Modules)
    (sur : Function.Surjective ((pullbackGlobalSections j ((Scheme.Modules.pullback i).obj L)) ∘
      (pullbackGlobalSections i L))) : Function.Surjective (pullbackSectionTop (j ≫ i) L) := by
  intro y
  let e := (Scheme.Modules.pullbackComp j i).app L
  obtain ⟨x, hx⟩ := sur (e.inv.val.app (op ⊤) y)
  change pullbackGlobalSections j _ (pullbackGlobalSections i L x) = _ at hx
  rw [pullbackGlobalSections_eq_pullbackSectionTop j, pullbackGlobalSections_eq_pullbackSectionTop i] at hx
  exact ⟨x, Scheme.Modules.inv_app_injective e _ ((pullbackSectionTop_comp j i L x).trans hx)⟩

end FanoThreefolds
