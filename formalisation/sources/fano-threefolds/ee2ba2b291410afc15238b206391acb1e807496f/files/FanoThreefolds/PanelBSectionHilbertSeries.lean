import FanoThreefolds.QuadricsNumerics
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.TwistAsTensorPower
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.HigherDirectImage
import StacksFrontier.AlgebraicGeometry.AmpleCharacterization.ClauseSixConverse
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularitySectionMultiplication
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
import FanoThreefolds.QuadricsRegularCurve

section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule)

universe u

namespace FanoThreefolds.PanelB

@[instance_reducible] noncomputable local instance pfaffianNumericsMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))

include hd ample in
/-- Negative powers of H have zero actual cohomology below the top degree. -/
theorem negativeTwistCohomology (n : ℤ) (negative : n < 0) (q : ℕ) (below : q < 3) :
    Subsingleton (cohomologyOverField k s (tensorPowModule X H n) q) := by
  let m := (-n).toNat
  have cast : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
  have pos : 0 < m := by omega
  have am := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m pos
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)
  let e := eqToIso (congrArg (tensorPowModule X H) (by omega : n = -(m : ℤ))) ≪≫
    (recognitionInversePowerIsoDual H m).some
  exact recognitionNegativeCohomology s hd (tensorPowModule X H (m : ℤ)) am e q (by omega)

include hd ample sq in
/-- Both intermediate cohomology groups vanish in every integral twist,
independently of very ampleness or a proposed presentation of the section ring. -/
theorem indexTwoIntermediateCohomology (n : ℤ) (q : ℕ) (positive : 0 < q) (below : q < 3) :
    Subsingleton (cohomologyOverField k s (tensorPowModule X H n) q) := by
  by_cases neg : n < 0
  · exact negativeTwistCohomology s hd H ample n neg q below
  let m := (n + 2).toNat
  have cast : (m : ℤ) = n + 2 := Int.toNat_of_nonneg (by omega)
  have pos : 0 < m := by omega
  have am := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H m pos
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)
  let e := (recognitionCanonicalTensorPowerIso s hd H sq (m : ℤ)).some ≪≫
    eqToIso (congrArg (tensorPowModule X H) (by omega : (m : ℤ) - 2 = n))
  exact recognitionCanonicalTwistVanishing s hd (tensorPowModule X H (m : ℤ)) am e q positive

private def sixHilbertValue (j : ℤ) : ℤ :=
  if 0 ≤ j then 5*j*(j+1)*(j+2) + 6*(j+1) else 0

include hd ample sq in
private theorem sixSectionRank (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5) (j : ℤ) :
    6 * (Module.finrank k (globalSectionsOverField k s (tensorPowModule X H j)) : ℤ) = sixHilbertValue j := by
  by_cases nonneg : 0 ≤ j
  · let m := j.toNat
    have cast : (m : ℤ) = j := Int.toNat_of_nonneg nonneg
    have h := indexTwoHilbertFunction s hd H ample sq m
    dsimp only at h
    rw [cube, cast] at h
    simpa only [sixHilbertValue, if_pos nonneg] using h
  · letI := negativeTwistCohomology s hd H ample j (lt_of_not_ge nonneg) 0 (by decide)
    rw [finrank_globalSectionsOverField k s (tensorPowModule X H j), Module.finrank_zero_of_subsingleton]
    simp [sixHilbertValue, nonneg]

private theorem seventhDegreeDifference (n : ℕ) :
    sixHilbertValue n - 7*sixHilbertValue (n-1 : ℤ) + 21*sixHilbertValue (n-2 : ℤ) -
      35*sixHilbertValue (n-3 : ℤ) + 35*sixHilbertValue (n-4 : ℤ) - 21*sixHilbertValue (n-5 : ℤ) +
      7*sixHilbertValue (n-6 : ℤ) - sixHilbertValue (n-7 : ℤ) =
      6*(if n = 0 then 1 else if n = 2 then -5 else if n = 3 then 5 else if n = 5 then -1 else 0) := by
  by_cases high : 7 ≤ n
  · have a (d : ℤ) (hd : d ≤ 7) : 0 ≤ (n : ℤ) - d := by omega
    have cast_nonnegative : (0 : ℤ) ≤ (n : ℤ) := by omega
    simp only [sixHilbertValue, if_pos cast_nonnegative, if_pos (a 1 (by decide)),
      if_pos (a 2 (by decide)), if_pos (a 3 (by decide)), if_pos (a 4 (by decide)),
      if_pos (a 5 (by decide)), if_pos (a 6 (by decide)), if_pos (a 7 (by decide)),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 5 by omega)]
    ring
  · have small : n ≤ 6 := by omega
    interval_cases n <;> decide

include hd ample sq in
/-- Coefficient identity for the actual section ring. Multiplication of its Hilbert
series by (1−t)⁷ gives 1−5t²+5t³−t⁵. Negative twists in this difference have zero sections. -/
theorem degreeFiveSectionHilbertNumerator (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5)
    (n : ℕ) :
    let h := fun (j : ℤ) => (Module.finrank k (globalSectionsOverField k s (tensorPowModule X H j)) : ℤ)
    h n - 7*h (n-1 : ℤ) + 21*h (n-2 : ℤ) - 35*h (n-3 : ℤ) + 35*h (n-4 : ℤ) - 21*h (n-5 : ℤ) +
      7*h (n-6 : ℤ) - h (n-7 : ℤ) =
      if n = 0 then 1 else if n = 2 then -5 else if n = 3 then 5 else if n = 5 then -1 else 0 := by
  intro h
  have six (j : ℤ) : 6*h j = sixHilbertValue j := sixSectionRank s hd H ample sq cube j
  have diff := seventhDegreeDifference n
  rw [← six, ← six, ← six, ← six, ← six, ← six, ← six, ← six] at diff
  omega

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

universe u
namespace FanoThreefolds.PanelB

@[instance_reducible] noncomputable local instance pfaffianRegularityMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Projection formula for the twist of the closed-image structure module, retaining
the actual supplied polarization under pullback of the relative hyperplane sheaf. -/
noncomputable def polarizedPushforwardTwistIso {k : Type u} [Field k] {X : Scheme.{u}}
    (r : ℕ) (j : X ⟶ projectiveSpaceOverRing r (.of k)) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H]
    (polar : (Scheme.Modules.pullback j).obj (projectiveSpaceTwistingSheaf r (Spec (.of k))) ≅ H) (n : ℤ) :
    projectiveTwist r ((Scheme.Modules.pushforward j).obj (_root_.SheafOfModules.unit X.ringCatSheaf)) n ≅
      (Scheme.Modules.pushforward j).obj (tensorPowModule X H n) := by
  let Y := projectiveSpaceOverRing r (.of k)
  let A : X.Modules := _root_.SheafOfModules.unit X.ringCatSheaf
  let L : Y.Modules := projectiveSpaceTwistingSheaf r (Spec (.of k))
  letI : Stacks.Ample.IsInvertibleModule Y L :=
    Stacks.ProjectiveSpace.isInvertibleModule_projectiveSpaceTwistingSheaf r (Spec (.of k))
  let Q : Y.Modules := tensorPowModule Y L n
  let p := Scheme.Modules.pushforward j
  letI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf Q :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (Stacks.Ample.isInvertibleModule_tensorPowModule Y L n)
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback j).obj L) :=
    isInvertible_pullbackObj j L
  let e : (Scheme.Modules.pullback j).obj Q ≅ tensorPowModule X H n :=
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso j L n ≪≫
      Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X _ H polar n
  let T := Stacks.ProjectionFormula.tensorRightInvertible Y Q
  let twist : projectiveTwist r (p.obj A) n ≅ T.obj (p.obj A) :=
    Stacks.ProjectiveSpace.projectiveTwistIsoTensorPowModule r (p.obj A) n ≪≫
      Stacks.AmpleCharacterization.tensorIsoTensorSheaf (X := Y) (p.obj A) Q ≪≫
      eqToIso (Stacks.ProjectionFormula.tensorRightInvertible_obj Y Q (p.obj A)).symm
  let projection : T.obj (p.obj A) ≅ p.obj ((Scheme.Modules.pullback j).obj Q) :=
    ((Stacks.ProjectionFormula.pushforwardTensorRightNatIso j Q).app A).symm ≪≫
      p.mapIso (Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf
        X.ringCatSheaf.property ((Scheme.Modules.pullback j).obj Q))
  exact twist ≪≫ projection ≪≫ p.mapIso e

/-- The range of intrinsic vanishings which gives 2-regularity after any polarized
closed embedding. The top-degree corner is H³(−H)=0 by Kodaira. -/
theorem indexTwo_regularVanishing {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (m : ℤ) (hm : 2 ≤ m) (q : ℕ) (hq : 0 < q) :
    Subsingleton (cohomologyOverField k s (tensorPowModule X H (m - q : ℤ)) q) := by
  let P := tensorPowModule X H
  let n := m - (q : ℤ)
  rcases lt_trichotomy q 3 with lt | eq | gt
  · exact indexTwoIntermediateCohomology s hd H ample sq n q (by omega) lt
  · have nn : -1 ≤ n := by dsimp only [n]; omega
    let b := (n + 2).toNat
    have cast : (b : ℤ) = n + 2 := Int.toNat_of_nonneg (by omega)
    have pos : 0 < b := by omega
    have am := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H b pos
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).mp ample)
    let e := (recognitionCanonicalTensorPowerIso s hd H sq (b : ℤ)).some ≪≫
      eqToIso (congrArg P (by omega : (b : ℤ)-2 = n))
    exact recognitionCanonicalTwistVanishing s hd (P (b : ℤ)) am e q (by omega)
  · exact ModuleCat.subsingleton_of_isZero
      (isZero_cohomologyOverField_of_topologicalKrullDim_le' k s (P n) hd.le gt)

/-- The image structure module in an index-two polarized closed embedding is m-regular
for every m≥2, in the conventional Castelnuovo–Mumford sense. -/
theorem indexTwoPushforward_regular {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (r : ℕ) (j : X ⟶ projectiveSpaceOverRing r (.of k)) [IsClosedImmersion j]
    (triangle : j ≫ projectiveSpaceToBase k r = s)
    (polar : (Scheme.Modules.pullback j).obj (projectiveSpaceTwistingSheaf r (Spec (.of k))) ≅ H) :
    let F := (Scheme.Modules.pushforward j).obj (_root_.SheafOfModules.unit X.ringCatSheaf)
    ∃ coh : F.IsCoherent, ∀ m : ℤ, 2 ≤ m → @IsMRegular k _ r F coh m := by
  intro F
  letI : IsLocallyNoetherian (projectiveSpaceOverRing r (.of k)) :=
    projectiveSpaceOver_isLocallyNoetherian r (Spec (.of k))
  letI : F.IsCoherent := Stacks.Chow.isCoherent_pushforwardStructureSheaf j
  refine ⟨inferInstance, fun m hm q hq _ => ?_⟩
  let p := projectiveSpaceToBase k r
  let n := m - (q : ℤ)
  let P := tensorPowModule X H
  have van := indexTwo_regularVanishing s hd H ample sq m hm q hq
  have source : Subsingleton (cohomologyOverField k (j ≫ p) (P n) q) := by
    change Subsingleton (cohomologyOverField k (j ≫ projectiveSpaceToBase k r) (P n) q)
    rw [triangle]
    exact van
  let cmp := cohomologyOverFieldIso k p (polarizedPushforwardTwistIso r j H polar n) q ≪≫
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k j p (P n) q).symm
  exact (isZero_cohomologyOverField_iff_isZero_hgroup k p (projectiveTwist r F n) q).1
    (ModuleCat.isZero_iff_subsingleton.mpr (cmp.toLinearEquiv.toEquiv.subsingleton_congr.mpr source))

end FanoThreefolds.PanelB
end
