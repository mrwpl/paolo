import FanoThreefolds.SexticConstructionNumbers
import FanoThreefolds.RecognitionSectionsCohomology
import FanoThreefolds.IntrinsicFixedDivisors
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularityGlobalGeneration
import StacksFrontier.AlgebraicGeometry.AmpleLocalGeneration.FromExtension

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Filter
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleZeroIso)
universe u
namespace FanoThreefolds.PanelB.DegreeOne.SexticEquation
noncomputable section

@[instance_reducible] local instance canonicalMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A nonzero section of a line on an integral scheme is an isomorphism if all sufficiently
positive twists have the same space dimension as the corresponding twists of the unit. -/
private theorem trivial_of_eventual_twistRanks {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X]
    (H Q : X.Modules) [Stacks.Ample.IsInvertibleModule X H] [Stacks.Ample.IsInvertibleModule X Q]
    (ample : Scheme.Modules.IsAmple X H) (v : Γ(Q, ⊤)) (hv : v ≠ 0)
    (equal : ∀ᶠ n : ℕ in atTop, let E := tensorPowModule X H (n : ℤ)
      Module.finrank k (globalSectionsOverField k s E) =
        Module.finrank k (globalSectionsOverField k s (Q ⊗ E))) : Nonempty (Q ≅ 𝟙_ X.Modules) := by
  classical
  letI := recognitionDivisorInvertible X Q
  letI : Q.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s Q
  let t := Stacks.SheafOfModules.sectionsOfTop Q v
  let φ : (𝟙_ X.Modules) ⟶ Q := Q.unitHomEquiv.symm t
  letI : Mono φ := isRegularSection_of_eval_top_ne_zero Q t ((Stacks.SheafOfModules.sectionsOfTop_eval_top Q v).trans_ne hv)
  obtain ⟨a, ha⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple H
    (Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X H ample) Q (isQuasicoherent_of_isCoherent Q)
    (_root_.SheafOfModules.IsCoherent.isFiniteType (M := Q))
  obtain ⟨b, hb⟩ := eventually_atTop.mp equal
  let n := max b a.toNat
  let E := tensorPowModule X H (n : ℤ)
  letI : Stacks.Ample.IsInvertibleModule X E := Stacks.Ample.isInvertibleModule_tensorPowModule X H _
  let T : X.Modules ⥤ X.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj E
  letI : T.IsEquivalence := Stacks.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X E
  letI : T.ReflectsIsomorphisms := reflectsIsomorphisms_of_full_and_faithful T
  letI : T.PreservesMonomorphisms := by infer_instance
  let A : X.Modules := (𝟙_ X.Modules) ⊗ E
  let B : X.Modules := Q ⊗ E
  let ψ : A ⟶ B := T.map φ
  letI : Mono ψ := Functor.map_mono T φ
  obtain ⟨σ, _⟩ := ha (n : ℤ) (by dsimp [n]; omega)
  let gen : B.GeneratingSections := _root_.SheafOfModules.GeneratingSections.equivOfIso
    (Stacks.AmplePullbackPart1.tensorIsoTensorModules X Q E) σ
  letI : Stacks.Ample.IsInvertibleModule X B :=
    (Stacks.SheafOfModules.isInvertible_schemeTensor X Q E (Stacks.RelativeVeryAmple.stacksIsInvertible X Q)
      (Stacks.RelativeVeryAmple.stacksIsInvertible X E)).toAlgebraicGeometry
  have cohE : E.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s E
  have cohB : B.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s B
  let unitIso : A ≅ E := λ_ E
  have cohA : A.IsCoherent := Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_of_iso unitIso.symm cohE
  letI : FiniteDimensional k (globalSectionsOverField k s A) := @recognitionSectionsFinite k _ X s _ A cohA
  letI : FiniteDimensional k (globalSectionsOverField k s B) := @recognitionSectionsFinite k _ X s _ B cohB
  let S : X.Modules ⥤ ModuleCat.{u} k := SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)) ⋙
    ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom
  let l : globalSectionsOverField k s A →ₗ[k] globalSectionsOverField k s B := (S.map ψ).hom
  let sectionIso : globalSectionsOverField k s A ≅ globalSectionsOverField k s E := S.mapIso unitIso
  have dims : Module.finrank k (globalSectionsOverField k s A) = Module.finrank k (globalSectionsOverField k s B) :=
    sectionIso.toLinearEquiv.finrank_eq.trans (hb n (le_max_left _ _))
  have inj : Function.Injective l := Stacks.AlgebraicGeometry.Modules.injective_app_of_mono ψ ⊤
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := l) dims).1 inj
  letI : Epi ψ := epi_of_isGeneratedByGlobalSections_of_surjective ψ ⟨gen⟩
    (surjective_sectionsMap_of_surjective_app_top ψ onto)
  letI : IsIso (T.map φ) := isIso_of_mono_of_epi ψ
  letI : IsIso φ := isIso_of_reflects_iso φ T
  exact ⟨(asIso φ).symm⟩

/-- Serre duality and negative Kodaira vanishing compute sections of `ω(n+2)` for
every nonnegative `n`. In degree zero this supplies a section of `ω(2)`, and the
large-degree calculation shows that its zero scheme is empty. -/
theorem canonicalTwist {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (F : SexticEquation k) (h : SexticAdmissible F) :
    Nonempty (canonicalBundle F.toSpec ≅ F.twist (-2)) := by
  let X := F.model
  let s := F.toSpec
  let H := F.twist 1
  let w := canonicalBundle s
  have hd := F.model_dimension h
  letI : IsProjectiveVariety k s := F.projectiveVariety h
  letI : IsIntegral X := F.model_isIntegral h
  letI : IsProper s := F.isProper_toSpec
  letI : Smooth s := h.2.2
  letI : MMP.Mori.IsVariety k s := (F.projectiveVariety h).toIsVariety
  letI : SmoothOfRelativeDimension 3 s :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 hd
  letI : Stacks.Ample.IsInvertibleModule X w := Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3
  letI : Stacks.Ample.IsInvertibleModule X H := F.invertible_twist h 1
  let P := tensorPowModule X H
  let Q := w ⊗ P 2
  letI : Stacks.Ample.IsInvertibleModule X Q :=
    (Stacks.SheafOfModules.isInvertible_schemeTensor X w (P 2)
      (Stacks.RelativeVeryAmple.stacksIsInvertible X w)
      (Stacks.RelativeVeryAmple.stacksIsInvertible X (P 2))).toAlgebraicGeometry
  have ample := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 (F.ample_twist_one h)
  have rank (n : ℕ) (N : X.Modules) (e : w ⊗ P (2 + (n : ℤ)) ≅ N) :
      6 * (Module.finrank k (globalSectionsOverField k s N) : ℤ) =
        (n : ℤ) * (n+1) * (n+2) + 6*(n+1) := by
    let j : ℤ := 2 + n
    letI : (P (-j)).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s _
    have ampj : Stacks.Ample.IsAmple X (P j) := by
      change Stacks.Ample.IsAmple X (tensorPowModule X H (2 + (n : ℤ)))
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H (2+n) (by omega) ample
    have eq := recognitionEulerNegativeDual s hd (P j)
      ampj (recognitionInversePowerIsoDual H j).some e
    have ev := (F.degree_and_euler h).2 (-j)
    change 6 * eulerCharacteristic k s (P (-j)) = _ at ev
    rw [eq] at ev
    rw [finrank_globalSectionsOverField]
    dsimp [j] at ev
    linear_combination -ev
  have rankQ := rank 0 Q (eqToIso (congrArg (fun j => w ⊗ P j) (by decide)))
  norm_num at rankQ
  letI : Nontrivial (globalSectionsOverField k s Q) :=
    Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : globalSectionsOverField k s Q)
  obtain ⟨eQ⟩ := trivial_of_eventual_twistRanks s H Q (F.ample_twist_one h) v hv (by
    filter_upwards [F.hilbertCubic h] with n hn
    let E := P (n : ℤ)
    have he : Module.finrank k (globalSectionsOverField k s E) =
        Module.finrank k (globalSectionsOverField k s (F.twist (n : ℤ))) := by
      rw [finrank_globalSectionsOverField, finrank_globalSectionsOverField]
      exact finrank_cohomologyOverField_eq_of_iso k s (F.twistPowerIso h n) 0
    have hn' : 6 * (Module.finrank k (globalSectionsOverField k s (F.twist (n : ℤ))) : ℤ) =
        (n : ℤ)*(n+1)*(n+2)+6*(n+1) := by exact_mod_cast hn
    have hq := rank n (Q ⊗ E)
      (whiskerLeftIso w (tensorPowModuleAddIso X H 2 n).symm ≪≫ (α_ w (P 2) E).symm)
    change Module.finrank k (globalSectionsOverField k s E) =
      Module.finrank k (globalSectionsOverField k s (Q ⊗ E))
    rw [he]
    omega)
  let cancel : P 2 ⊗ P (-2) ≅ 𝟙_ X.Modules :=
    tensorPowModuleAddIso X H 2 (-2) ≪≫ tensorPowModuleZeroIso X H
  exact ⟨(ρ_ w).symm ≪≫ whiskerLeftIso w cancel.symm ≪≫ (α_ w (P 2) (P (-2))).symm ≪≫
    whiskerRightIso eQ (P (-2)) ≪≫ λ_ (P (-2)) ≪≫ F.twistPowerIso h (-2)⟩

end
end FanoThreefolds.PanelB.DegreeOne.SexticEquation

