import FanoThreefolds.ClaudeDeformationInvariantsUnit06
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleBaseChange
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.BaseChange

/-!
# Unit 07: the relative anticanonical sheaf of an actual Fano family

`ω_{Y/B} = Ω³_{Y/B}` is invertible (Unit 06 gives relative dimension three), its dual restricts
on every rational fibre to the intrinsic anticanonical sheaf `sheafDual (canonicalBundle _)` of
that fibre (base change of differential forms, Stacks 0FL5, and of duals of finite locally free
modules), so `χ(X_q, -K_{X_q})` is the same for all rational points `q` of a connected base.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

/-- The relative canonical sheaf `Ω³_{Y/B}` of the actual family. -/
noncomputable abbrev relCanonical {B : Scheme.{u}} {b : B ⟶ Spec (.of k)} (D : FanoFamily B b) :
    D.total.Modules :=
  Scheme.Hom.relativeDifferentialForms D.f 3

theorem relCanonical_invertible {B : Scheme.{u}} {b : B ⟶ Spec (.of k)} (D : FanoFamily B b)
    [ConnectedSpace B] (p : Spec (.of k) ⟶ B) (hp : p ≫ b = 𝟙 _) :
    Stacks.SheafOfModules.IsInvertible D.total.presheaf D.total.ringCatSheaf.2
      (relCanonical D) := by
  have := fanoFamily_smoothOfRelativeDimension_three D p hp
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
    (Stacks.Discriminant.isInvertible_relativeDifferentialForms D.f 3)

theorem relAnticanonical_invertible {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) [ConnectedSpace B] (p : Spec (.of k) ⟶ B) (hp : p ≫ b = 𝟙 _) :
    Stacks.SheafOfModules.IsInvertible D.total.presheaf D.total.ringCatSheaf.2
      (sheafDual (relCanonical D)) := by
  have := relCanonical_invertible D p hp
  exact Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf D.total.presheaf
    D.total.ringCatIsSheaf (relCanonical D)

/-- Base change of top forms to the actual rational fibre. -/
noncomputable def fibreCanonicalIso {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) (q : Spec (.of k) ⟶ B) :
    (Scheme.Modules.pullback (pullback.fst D.f q)).obj (relCanonical D) ≅
      canonicalBundle (fiberObject D.f q).map :=
  @asIso _ _ _ _ (Scheme.Hom.relativeDifferentialFormsMap (pullback.fst D.f q) D.f
      (pullback.snd D.f q) q (IsPullback.of_hasPullback D.f q).w 3)
    (Scheme.Hom.isIso_relativeDifferentialFormsMap_of_isPullback _ _ _ _
      (IsPullback.of_hasPullback D.f q) 3)

/-- Base change of the relative anticanonical sheaf to the actual rational fibre. -/
noncomputable def fibreAnticanonicalIso {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) [ConnectedSpace B] (p : Spec (.of k) ⟶ B) (hp : p ≫ b = 𝟙 _)
    (q : Spec (.of k) ⟶ B) :
    (Scheme.Modules.pullback (pullback.fst D.f q)).obj (sheafDual (relCanonical D)) ≅
      sheafDual (canonicalBundle (fiberObject D.f q).map) := by
  letI := relCanonical_invertible D p hp
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank (relCanonical D) 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one _ _).1
      inferInstance
  have hdual : IsIso (Stacks.Chow.pullbackDualMap (pullback.fst D.f q) (relCanonical D)) :=
    Stacks.Chow.pullbackDualMap_isIso (pullback.fst D.f q) (relCanonical D)
      (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (relCanonical D) 1)
  exact @asIso _ _ _ _ (Stacks.Chow.pullbackDualMap (pullback.fst D.f q) (relCanonical D))
      hdual ≪≫
    ((Stacks.AlgebraicGeometry.ReflexiveModules.dualFunctor _).mapIso
      (fibreCanonicalIso D q).op).symm

/-- `χ(X_q, -K_{X_q})` is independent of the rational point `q` of a connected base. -/
theorem fanoFamily_anticanonical_eulerSum_eq {B : Scheme.{u}} {b : B ⟶ Spec (.of k)}
    (D : FanoFamily B b) [ConnectedSpace B] (p : Spec (.of k) ⟶ B) (hp : p ≫ b = 𝟙 _)
    (q r : Spec (.of k) ⟶ B) :
    eulerSum k (fiberObject D.f q).map (sheafDual (canonicalBundle (fiberObject D.f q).map)) =
      eulerSum k (fiberObject D.f r).map
        (sheafDual (canonicalBundle (fiberObject D.f r).map)) := by
  have h := fanoFamily_eulerSum_eq D (sheafDual (relCanonical D))
    (relAnticanonical_invertible D p hp) q r
  exact (eulerSum_congr k (fiberObject D.f q).map (fibreAnticanonicalIso D p hp q)).symm.trans
    (h.trans (eulerSum_congr k (fiberObject D.f r).map (fibreAnticanonicalIso D p hp r)))

end FanoThreefolds.PanelF.Claude20261208
