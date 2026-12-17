import FanoThreefolds.CubicPicardAmbient
import FanoThreefolds.CubicPicardAdic
import FanoThreefolds.CubicTransport
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzSerreConditionAlgebraization
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.FormalPicardAlgebraization

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.Picard (ofScheme schemePullbackClass schemePullbackClass_comp
  picardRepresentative classOf_picardRepresentative pullbackClass_classOf)
open Stacks.PuncturedSpectrumPicard (classModule)
open Stacks.Algebraization

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

set_option maxHeartbeats 1400000 in
/-- Algebraization of a tower of invertible modules along an ample Cartier divisor of a
proper factorial S₃ variety. The global invertible sheaf restricts to the prescribed
class on the bottom stage. -/
theorem exists_ambient_picardClass_of_idealPowerStageModules
    {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) [IsProperVariety k p]
    [IsNoetherian P] (D : P.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (hamp : Scheme.Modules.IsAmple P (Stacks.Divisors.divisorSheaf D))
    (hS : letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
          HasPropertySk P 3) (hd : ((3 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim P)
    (hfactorial : ∀ x : P, UniqueFactorizationMonoid (P.presheaf.stalk x))
    (c₀ : ofScheme (D ^ (0 + 1)).subscheme) (M : Stacks.Coherent.IdealPowerStageModules D)
    (hM : ∀ n, Scheme.Modules.IsFiniteLocallyFree (M.obj n))
    (h₀ : Nonempty (M.obj 0 ≅ classModule c₀)) :
    ∃ a : ofScheme P, schemePullbackClass (D ^ (0 + 1)).subschemeι a = c₀ := by
  classical
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have hfree : IsFiniteLocallyFreeAdic D M.adicSystem :=
    fun n => ⟨M.obj n, hM n, ⟨eqToIso (M.adicSystem_obj n).symm⟩⟩
  obtain ⟨G, ⟨e⟩, V, hV, hG⟩ :=
    exists_completion_iso_of_hasPropertySk_three p D hamp M.adicSystem hfree hd hS
  letI : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have hrange : Set.range (D ^ (0 + 1)).subschemeι.base ⊆ (V : Set P) := by
    change Set.range (D ^ (0 + 1)).subschemeι ⊆ (V : Set P)
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ]
    exact hV
  obtain ⟨j, hj, ⟨ej⟩⟩ := M.exists_pullback_iso_of_completion_iso V hrange
    (restrictCoherentModules V.ι G)
    ((completionRestrictOpenIso V.ι D G).symm ≪≫ Functor.isoWhiskerRight e _)
  let GV := (restrictCoherentModules V.ι G).obj
  obtain ⟨W, hW, hinv⟩ :=
    Stacks.PuncturedSpectrumPicard.exists_opens_isInvertible_of_pullback_iso
      GV hG j c₀ (ej ≪≫ h₀.some)
  have hjW : Set.range j.base ⊆ Set.range W.ι.base := by rwa [Scheme.Opens.range_ι]
  let j' := IsOpenImmersion.lift W.ι j hjW
  have hj' : j' ≫ W.ι = j := IsOpenImmersion.lift_fac _ _ _
  let cW := W.toScheme.picardClass ((Scheme.Modules.pullback W.ι).obj GV) hinv
  have hW0 : schemePullbackClass j' cW = c₀ := by
    refine (pullbackClass_classOf j'.toLRSHom.toShHom _ hinv).trans ?_
    rw [← classOf_picardRepresentative _ c₀]
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr
      ⟨(Scheme.Modules.pullbackComp j' W.ι).app GV ≪≫
        (Scheme.Modules.pullbackCongr hj').app GV ≪≫ ej ≪≫ h₀.some⟩
  let U := V.ι ''ᵁ W
  let eW := V.ι.isoImage W
  obtain ⟨a, ha⟩ := surjective_open_picard_of_factorial_complement U
    (fun x _ => hfactorial x) (schemePullbackClass eW.inv cW)
  have triangle : (j' ≫ eW.hom) ≫ U.ι = (D ^ (0 + 1)).subschemeι := by
    rw [Category.assoc, Scheme.Hom.isoImage_hom_ι, ← Category.assoc j', hj', hj]
  refine ⟨a, ?_⟩
  rw [← triangle, ← schemePullbackClass_comp, ha, schemePullbackClass_comp,
    Category.assoc, eW.hom_inv_id, Category.comp_id, hW0]

/-- Every Picard class of the cubic extends to ambient projective four-space along
the supplied closed immersion. -/
theorem surjective_pullbackPicardHom_cubic {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion j]
    (F : polyGrading k 4 3) (hF : (F : MvPolynomial (Fin 5) k) ≠ 0)
    (hJ : j.ker = cubicIdeal k F) : Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom j) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let p := projToSpecCoeff k 4
  let D := cubicIdeal k F
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 4
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  letI : IsVariety k p := IsVariety.mk
  letI : IsProperVariety k p := IsProperVariety.mk
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace P := (quasiCompact_iff_compactSpace p).mp inferInstance
  letI : IsNoetherian P := ⟨⟩
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D := cubicEquation_cartier k F hF
  obtain ⟨hS, h4, hfactorial⟩ := projectiveFour_serre_dimension_factorial k
  have hd : ((3 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim P := by rw [h4]; norm_num
  have hs : Function.Surjective (schemePullbackClass (D ^ (0 + 1)).subschemeι) := by
    intro c
    obtain ⟨M, hM, h₀⟩ := exists_picard_idealPowerStageModules k D inferInstance c
    exact exists_ambient_picardClass_of_idealPowerStageModules p D (isAmple_cubic_divisorSheaf k F hF)
      hS hd hfactorial c M hM h₀
  have hD : Function.Surjective (schemePullbackClass D.subschemeι) := by
    have hbase : D ^ (0 + 1 : ℕ) = D := pow_one D
    exact (congrArg (fun I : P.IdealSheafData =>
      Function.Surjective (schemePullbackClass I.subschemeι)) hbase).mp hs
  obtain ⟨e, he⟩ := exists_equationPresentation j F hJ
  intro c
  obtain ⟨a, ha⟩ := hD (schemePullbackClass e.inv c)
  refine ⟨a, ?_⟩
  rw [← schemePullbackClass_eq_pullbackPicardHom, ← he, ← schemePullbackClass_comp, ha,
    schemePullbackClass_comp, e.hom_inv_id, Stacks.Picard.schemePullbackClass_id]

end FanoThreefolds
