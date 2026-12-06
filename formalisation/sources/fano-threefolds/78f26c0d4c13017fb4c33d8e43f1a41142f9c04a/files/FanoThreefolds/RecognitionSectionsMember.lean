import FanoThreefolds.RecognitionSections
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularityGlobalGeneration

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso)

universe u
namespace FanoThreefolds

@[instance_reducible] noncomputable local instance recognitionSectionsMemberMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The scheme presentation of invertibility used by Cartier zero schemes agrees
definitionally with the one used by the polarization. -/
theorem recognitionDivisorInvertible (X : Scheme.{u}) (L : X.Modules)
    [hL : Stacks.Ample.IsInvertibleModule X L] :
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL

attribute [local instance] recognitionDivisorInvertible

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)
  (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
  [IsAlgClosed k] [CharZero k] (ample : Scheme.Modules.IsAmple X H)
  (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3)

include hd ample square in
/-- All positive structure-sheaf cohomology vanishes for this intrinsic polarization. -/
theorem recognitionStructureCohomology (q : ℕ) (hq : 0 < q) :
    Subsingleton (cohomologyOverField k s (SheafOfModules.unit X.ringCatSheaf) q) := by
  have ha := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H 2 (by decide)
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)
  exact recognitionCanonicalTwistVanishing s hd (tensorPowModule X H 2) ha
    ((recognitionCanonicalTensorPowerIso s hd H square 2).some ≪≫ tensorPowModuleZeroIso X H) q hq

include hd ample square cube in
/-- Every nonzero member of the polarization is an effective Cartier divisor. All sections
of its restricted polarization lift, and their actual space over the ground field has
dimension four. This conclusion also applies to singular or nonreduced members. -/
theorem recognitionFundamentalMemberRestriction (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
      Stacks.Divisors.IsEffectiveCartierDivisor D ∧
      Function.Surjective (pullbackGlobalSections D.subschemeι H) ∧
      Module.finrank k (globalSectionsOverField k (D.subschemeι ≫ s)
        ((Scheme.Modules.pullback D.subschemeι).obj H)) = 4 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let D := zeroScheme X H (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  let O := SheafOfModules.unit X.ringCatSheaf
  let g : H ⟶ (Scheme.Modules.pushforward i).obj G :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app H
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  obtain ⟨hfg, hseq⟩ := shortExact_zeroScheme_of_isRegularSection X H t reg
  obtain ⟨δ, hinj, hex, hδ, _⟩ := exists_cohomologyOverField_longExactSequence k s hseq
  letI : Subsingleton (cohomologyOverField k s O 1) :=
    recognitionStructureCohomology s hd H ample square 1 (by decide)
  have hsur : Function.Surjective (cohomologyOverFieldMap k s g 0).hom :=
    fun y => (hδ 0 y).mp (Subsingleton.elim _ _)
  refine ⟨reg, (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg, ?_, ?_⟩
  · rw [pullbackGlobalSections_eq_unit]
    exact (surjective_cohomologyOverFieldMap_zero_iff k s g).mp hsur
  · letI : H.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s H
    letI := finiteDimensional_cohomologyOverField_of_isProper k s H 0
    let f₀ : cohomologyOverField k s O 0 →ₗ[k] cohomologyOverField k s H 0 :=
      (cohomologyOverFieldMap k s (H.unitHomEquiv.symm t) 0).hom
    let g₀ : cohomologyOverField k s H 0 →ₗ[k]
        cohomologyOverField k s ((Scheme.Modules.pushforward i).obj G) 0 :=
      (cohomologyOverFieldMap k s g 0).hom
    have hf : Function.Injective f₀ := hinj
    have hg : Function.Surjective g₀ := hsur
    have hker : LinearMap.ker g₀ = LinearMap.range f₀ := LinearMap.exact_iff.mp (hex 0)
    have hdim := g₀.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, hker, LinearMap.finrank_range_of_inj hf] at hdim
    have hsource : Module.finrank k (cohomologyOverField k s H 0) = 5 :=
      (finrank_globalSectionsOverField k s H).symm.trans
        (recognitionSectionCount s hd H ample square cube)
    have hconst := recognitionConstantRank s
    have hresult : Module.finrank k (cohomologyOverField k s
        ((Scheme.Modules.pushforward i).obj G) 0) + Module.finrank k (cohomologyOverField k s O 0) =
        Module.finrank k (cohomologyOverField k s H 0) := hdim
    change Module.finrank k (globalSectionsOverField k (i ≫ s) G) = 4
    rw [finrank_globalSectionsOverField, finrank_cohomologyOverField_pushforward_of_isClosedImmersion]
    change Module.finrank k (cohomologyOverField k s O 0) = 1 at hconst
    omega

include hd ample square cube in
/-- The fundamental linear system has an actual nonzero regular member over the original
field. Every section of its four-dimensional restricted polarization lifts to the threefold. -/
theorem recognitionExistsFundamentalMember :
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧
      let D := zeroScheme X H (t.eval (op ⊤))
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧
        Stacks.Divisors.IsEffectiveCartierDivisor D ∧
        Function.Surjective (pullbackGlobalSections D.subschemeι H) ∧
        Module.finrank k (globalSectionsOverField k (D.subschemeι ≫ s)
          ((Scheme.Modules.pullback D.subschemeι).obj H)) = 4 := by
  have hcount := recognitionSectionCount s hd H ample square cube
  letI : Nontrivial (globalSectionsOverField k s H) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.PresheafOfModules.sectionOfTop H.val x
  have heval : t.eval (op ⊤) = x := Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have ht : t.eval (op ⊤) ≠ 0 := by rwa [heval]
  exact ⟨t, ht, recognitionFundamentalMemberRestriction s hd H ample square cube t ht⟩

end FanoThreefolds
