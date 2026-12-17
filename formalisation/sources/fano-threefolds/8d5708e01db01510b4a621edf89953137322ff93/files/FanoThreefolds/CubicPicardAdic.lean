import FanoThreefolds.CubicPicardLefschetz
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.IdealPowerTowerSystem
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Picard (ofScheme schemePullbackClass picardRepresentative classOf_picardRepresentative)
open Stacks.Coherent (IdealPowerStageModules idealPowerStageSucc)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

private theorem representativePullbackIso {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    {a : ofScheme Z} {b : ofScheme Y} (h : schemePullbackClass g a = b) :
    Nonempty ((Scheme.Modules.pullback g).obj (picardRepresentative Z.toRingedSpace a).obj ≅
      (picardRepresentative Y.toRingedSpace b).obj) :=
  (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _
    (Stacks.RingedSpace.modulePullback_isInvertible_of g.toLRSHom.toShHom _
      (picardRepresentative Z.toRingedSpace a).property)
    (picardRepresentative Y.toRingedSpace b).property).1
      (h.trans (classOf_picardRepresentative Y.toRingedSpace b).symm)

/-- An invertible sheaf on the bottom stage of an effective Cartier divisor in projective
four-space extends to a compatible system of coherent, finite locally free sheaves on all
ideal-power thickenings. The transition maps are isomorphisms of actual pullbacks. -/
theorem exists_picard_idealPowerStageModules (k : Type u) [Field k]
    (D : (AlgebraicGeometry.Proj (polyGrading k 4)).IdealSheafData)
    (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (c₀ : ofScheme (D ^ (0 + 1)).subscheme) :
    ∃ M : IdealPowerStageModules D, (∀ n, Scheme.Modules.IsFiniteLocallyFree (M.obj n)) ∧
      Nonempty (M.obj 0 ≅ (picardRepresentative _ c₀).obj) := by
  obtain ⟨c, hzero, compatible⟩ := exists_compatible_picard_idealPowers k D hD c₀
  subst c₀
  let line (n : ℕ) : (D ^ (n + 1)).subscheme.Modules := (picardRepresentative _ (c n)).obj
  have hinv (n : ℕ) : Stacks.SheafOfModules.IsInvertible (D ^ (n + 1)).subscheme.presheaf
      (D ^ (n + 1)).subscheme.ringCatSheaf.2 (line n) := (picardRepresentative _ (c n)).property
  letI hp : IsProper (projToSpecCoeff k 4) :=
    Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 4
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading k 4)) :=
    LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 4)
  let M : IdealPowerStageModules D := {
    obj := line
    isCoherent n := @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible
      (D ^ (n + 1)).subscheme (isLocallyNoetherian_of_isClosedImmersion (D ^ (n + 1)).subschemeι)
      (line n) (hinv n)
    transitionIso n := (representativePullbackIso (idealPowerStageSucc D n) (compatible n)).some }
  refine ⟨M, ?_, ⟨Iso.refl _⟩⟩
  intro n
  let Y := (D ^ (n + 1)).subscheme
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (line n) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf Y.ringCatSheaf.2
      (line n)).1 (hinv n)
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (line n) 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_one_of_isInvertible Y (line n)
  exact (Scheme.Modules.isFiniteLocallyFree_iff (line n)).2
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (line n) 1)

end FanoThreefolds
