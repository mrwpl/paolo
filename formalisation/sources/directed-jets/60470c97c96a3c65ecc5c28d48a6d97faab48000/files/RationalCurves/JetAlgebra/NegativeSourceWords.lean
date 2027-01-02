import RationalCurves.JetAlgebra.GeneratedPowerActions
import RationalCurves.JetAlgebra.TwistedGeneratorDegree

/-! Canonical negative-power sources of actual words in homogeneous maps.
The source is the tensor of the specified generator sheaves; the comparison
with A^(-sum of twists) is an actual isomorphism, not a degree comparison.
The tensor/sheafification comparison is pinned Apache-2.0 support. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {Y : Scheme.{u}}

def negative_succ_iso (L : Y.Modules) (n : ℕ) :
    moduleNegativePower L (n+1) ≅ dual L ⊗ moduleNegativePower L n :=
  tensorIsoTensorObj _ _

def negative_one_iso (L : Y.Modules) : moduleNegativePower L 1 ≅ dual L :=
  negative_succ_iso L 0 ≪≫ (ρ_ (dual L))

def negative_two_iso (L : Y.Modules) : moduleNegativePower L 2 ≅ dual L ⊗ dual L :=
  negative_succ_iso L 1 ≪≫ tensorIso (Iso.refl _) (negative_one_iso L)

def negative_add_iso (L : Y.Modules) : ∀ p q : ℕ,
    moduleNegativePower L (p+q) ≅ moduleNegativePower L p ⊗ moduleNegativePower L q
  | 0, q => eqToIso (congrArg (moduleNegativePower L) (Nat.zero_add q)) ≪≫
      (λ_ (moduleNegativePower L q)).symm
  | p+1, q =>
    eqToIso (congrArg (moduleNegativePower L) (by omega : p+1+q=p+q+1)) ≪≫
      negative_succ_iso L (p+q) ≪≫
      tensorIso (Iso.refl _) (negative_add_iso L p q) ≪≫
      (α_ (dual L) (moduleNegativePower L p) (moduleNegativePower L q)).symm ≪≫
      tensorIso (negative_succ_iso L p).symm (Iso.refl _)

namespace HomogeneousFamily
variable {S : Y.GradedQCAlgebra} {ι : Type} (F : HomogeneousFamily S ι)

def wordSource (F : HomogeneousFamily S ι) : (t : ℕ) → (Fin t → ι) → Y.Modules
  | 0, _ => 𝟙_ Y.Modules
  | t+1, a => F.source (a 0) ⊗ wordSource F t (fun j => a j.succ)

def wordSourceNegativeIso (F : HomogeneousFamily S ι) (L : Y.Modules) (ν : ι → ℕ)
    (e : ∀ j, F.source j ≅ moduleNegativePower L (ν j)) :
    ∀ (t : ℕ) (a : Fin t → ι),
      F.wordSource t a ≅ moduleNegativePower L (∑ j, ν (a j))
  | 0, a => eqToIso (by simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl)
  | t+1, a =>
    tensorIso (e (a 0)) (wordSourceNegativeIso F L ν e t (fun j => a j.succ)) ≪≫
      (negative_add_iso L (ν (a 0)) (∑ j : Fin t, ν (a j.succ))).symm ≪≫
      eqToIso (congrArg (moduleNegativePower L) (Fin.sum_univ_succ (fun j => ν (a j))).symm)

end HomogeneousFamily
end
end RationalCurves.JetAlgebra
