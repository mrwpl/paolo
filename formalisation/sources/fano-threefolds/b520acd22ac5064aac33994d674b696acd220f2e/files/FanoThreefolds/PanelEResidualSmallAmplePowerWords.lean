import FanoThreefolds.PanelEResidualSmallAmpleAtlas
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso)
open Stacks.AlgebraicGeometry.AffineOpenTensorSections (tensorMod)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas.ModelPower

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

@[instance_reducible] local instance smallAmpleModelMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

def word {X : Scheme.{u}} (A : X.Modules) : ℕ → X.Modules
  | 0 => A
  | q+1 => tensorMod (word A q) A

theorem tensorInv {X : Scheme.{u}} (L H : X.Modules) (a : Stacks.Ample.IsInvertibleModule X L)
    (b : Stacks.Ample.IsInvertibleModule X H) : Stacks.Ample.IsInvertibleModule X (tensorMod L H) :=
  (Stacks.SheafOfModules.isInvertible_schemeTensor X L H
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 a)
    ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 b)).toAlgebraicGeometry

theorem wordInv {X : Scheme.{u}} (A : X.Modules) [a : Stacks.Ample.IsInvertibleModule X A] :
    ∀ q, Stacks.Ample.IsInvertibleModule X (word A q)
  | 0 => a
  | q+1 => tensorInv (word A q) A (wordInv A q) a

private def wordPower {X : Scheme.{u}} (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    ∀ q : ℕ, word A q ≅ tensorPowModule X A ((q+1 : ℕ) : ℤ)
  | 0 => (tensorPowModuleOneIso X A).symm
  | q+1 => whiskerRightIso (wordPower A q) A ≪≫
      whiskerLeftIso _ (tensorPowModuleOneIso X A).symm ≪≫
      tensorPowModuleAddIso X A ((q+1 : ℕ) : ℤ) 1 ≪≫
      eqToIso (congrArg (tensorPowModule X A) (by push_cast <;> omega))

theorem dualInv {X : Scheme.{u}} (H : X.Modules) [i : Stacks.Ample.IsInvertibleModule X H] :
    Stacks.Ample.IsInvertibleModule X (dualSheaf H) := by
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 i
  exact (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatSheaf.2 H).toAlgebraicGeometry

private def evaluationIso {X : Scheme.{u}} (H : X.Modules) [i : Stacks.Ample.IsInvertibleModule X H] :
    tensorMod (dualSheaf H) H ≅ SheafOfModules.unit X.ringCatSheaf := by
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 i
  exact @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 H)
    (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 H)

private def swappedEvaluation {X : Scheme.{u}} (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H] :
    tensorMod H (dualSheaf H) ≅ SheafOfModules.unit X.ringCatSheaf :=
  Stacks.SheafOfModules.tensorSheafBraiding X.presheaf X.ringCatSheaf.2 H (dualSheaf H) ≪≫ evaluationIso H

private def cancelDual {X : Scheme.{u}} (L H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (q : tensorMod L (dualSheaf H) ≅ SheafOfModules.unit X.ringCatSheaf) : L ≅ H :=
  (ρ_ L).symm ≪≫ whiskerLeftIso L (evaluationIso H).symm ≪≫
    (α_ L (dualSheaf H) H).symm ≪≫ whiskerRightIso q H ≪≫ λ_ H

variable {k : Type u} [Field k] {m n : ℕ} {d : Fin m → ℕ} {F : ∀ l, polyGrading k n (d l)}
  {K : Type v} [Field K] [Algebra k K]

def wordChange {L : (atlasScheme d F).Modules} {M : (atlasScheme d (extended d F K)).Modules}
    [Stacks.Ample.IsInvertibleModule _ L] [Stacks.Ample.IsInvertibleModule _ M] (C : Comparison d F K L M) :
    ∀ q, Comparison d F K (word L q) (word M q)
  | 0 => C
  | q+1 => by
    letI := wordInv L q
    letI := wordInv M q
    letI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
    letI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule M
    letI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule (word L q)
    letI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule (word M q)
    exact (wordChange C q).tensor C

theorem ratio_iff_power {X : Scheme.{u}} (A H : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    [Stacks.Ample.IsInvertibleModule X H] (q : ℕ) :
    Nonempty (tensorMod (word A q) (dualSheaf H) ≅ SheafOfModules.unit _) ↔
      Nonempty (tensorPowModule X A ((q+1 : ℕ) : ℤ) ≅ H) :=
  ⟨fun ⟨e⟩ => ⟨(wordPower A q).symm ≪≫ cancelDual _ H e⟩,
    fun ⟨f⟩ => ⟨whiskerRightIso (wordPower A q ≪≫ f) (dualSheaf H) ≪≫ swappedEvaluation H⟩⟩

end FanoThreefolds.PanelE.SmallAmpleAtlas.ModelPower
