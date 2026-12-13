import FanoThreefolds.APIK3SectionsUnit01
import FanoThreefolds.APIK3SectionsUnit02
import FanoThreefolds.PanelEGenusTwoSexticRecognition
import FanoThreefolds.LowGenusThreeRecognition
import FanoThreefolds.LowGenusFourRecognition
import FanoThreefolds.LowGenusFiveRecognition

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.API20261207

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem k3SectionsStatement_proved : K3SectionsStatement.{u} := by
  classical
  refine fun k _ _ _ X s _ _ dim ample rho index => ?_
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let volume := selfIntersectionNumber k s (𝟙 X) 3 dim.le A
  have model : ∃ (n : ℕ) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)),
      Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ A) := by
    by_cases two : volume = 2
    · obtain ⟨π, complete, _⟩ :=
        (genusTwoRecognitionStatement_proved k X s dim ample rho index two).2.2
      exact ⟨3, π, complete.2.1⟩
    by_cases four : volume = 4
    · obtain ⟨j, _, complete, _⟩ :=
        LowGenus.genusThreeRecognitionStatement_proved k X s dim ⟨ample, rho, index, four⟩
      exact ⟨4, j, complete.2.1⟩
    by_cases six : volume = 6
    · obtain ⟨j, _, complete, _⟩ :=
        LowGenus.genusFourRecognitionStatement_proved k X s dim ⟨ample, rho, index, six⟩
      exact ⟨5, j, complete.2.1⟩
    by_cases eight : volume = 8
    · obtain ⟨j, _, complete, _⟩ :=
        LowGenus.genusFiveRecognitionStatement_proved k X s dim ⟨ample, rho, index, eight⟩
      exact ⟨6, j, complete.2.1⟩
    obtain ⟨n, j, _, _, _, pol, _⟩ := anticanonicalMapStatement_proved k X s dim ample rho index
    exact ⟨n, j, pol⟩
  obtain ⟨n, j, ⟨e⟩⟩ := model
  obtain ⟨t, nz, sm⟩ := exists_smooth_polarized_member s A j e
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have reg := isRegularSection_of_eval_top_ne_zero A t nz
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι D
  letI intD : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim A ample
    (indexOneAnticanonicalGenerator s dim ample rho index) t nz
  letI cart : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  have ds := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D cart (d := 2) dim
  refine ⟨t, nz, reg, intD, sm, ds,
    smooth_member_top_forms s dim A (Iso.refl A) t reg intD sm ds,
    (anticanonicalMember_square_and_irregularity s dim A (Iso.refl A) ample t reg ds).2,
    isAmple_pullback_of_isFinite i A ample, ?_,
    (anticanonicalMemberKernel s dim A (Iso.refl A) ample t nz).1⟩
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 dim.le
    (fun _ => A) D ds.le
    ((Scheme.Modules.pullbackId X).app A ≪≫ invertibleSheafIsoZeroSchemeOfIsRegularSection A t reg)
  simp only [Category.comp_id] at cut
  exact (PanelG.RegularCut.intersectionNumber_restricted_source s i 2 ds.le (fun _ => A)).symm.trans cut.symm

end FanoThreefolds.PanelE.API20261207
