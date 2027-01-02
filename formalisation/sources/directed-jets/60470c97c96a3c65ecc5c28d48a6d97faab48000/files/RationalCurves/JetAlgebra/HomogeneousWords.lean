import RationalCurves.JetAlgebra.NegativeSourceWords

/-! Actual sheaf morphisms for words in the homogeneous coefficient maps.
Their sources are the tensor words, and their images lie in the constructed
power pieces. Generation over the radial quotient remains separate. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι : Type} (F : HomogeneousFamily S ι)

def wordWeight (t : ℕ) (a : Fin t → ι) : ℕ := ∑ j, F.weight (a j)

theorem wordWeight_succ (t : ℕ) (a : Fin (t+1) → ι) :
    F.wordWeight (t+1) a = F.weight (a 0) + F.wordWeight t (fun j => a j.succ) :=
  Fin.sum_univ_succ _

def wordMap (F : HomogeneousFamily S ι) : ∀ (t : ℕ) (a : Fin t → ι),
    F.wordSource t a ⟶ S.part (F.wordWeight t a)
  | 0, a => S.one ≫ eqToHom (by simp [wordWeight])
  | t+1, a =>
    (F.arrow (a 0) ⊗ₘ wordMap F t (fun j => a j.succ)) ≫
      S.mul (F.weight (a 0)) (F.wordWeight t (fun j => a j.succ)) ≫
      eqToHom (congrArg S.part (F.wordWeight_succ t a).symm)

theorem wordMap_landsIn_power [Fintype ι] (t : ℕ) (a : Fin t → ι) :
    F.LandsIn (F.wordMap t a) t := by
  induction t with
  | zero => exact F.landsIn_zero _
  | succ t ih =>
    dsimp only [wordMap]
    exact F.landsIn_generator_mul_transport (ih (fun j => a j.succ)) (a 0)
      (F.wordWeight_succ t a).symm

end HomogeneousFamily
end
end RationalCurves.JetAlgebra
