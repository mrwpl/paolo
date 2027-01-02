import RationalCurves.JetAlgebra.UnitSectionRead
import RationalCurves.JetAlgebra.ProductGenerators

/-! Actual local tensor sections of homogeneous word sources and their
product reading in the based-jet algebra. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι : Type}

def wordSection (F : HomogeneousFamily S ι) (V : Y.Opens) (e : ∀ j, Γ(F.source j,V)) :
    ∀ (p : ℕ) (a : Fin p → ι),
    Γ(F.wordSource p a,V)
  | 0, _ => (show Γ(𝟙_ Y.Modules,V) from (1 : Γ(Y,V)))
  | p+1, a => tensorSections (F.source (a 0)) (F.wordSource p (fun j => a j.succ)) V
      (e (a 0)) (wordSection F V e p (fun j => a j.succ))
end HomogeneousFamily

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (k : ℕ) (V : C.toScheme.affineOpens)
  {ι : Type} [Fintype ι] (F : HomogeneousFamily (fullJetAlgebra X C f k) ι)
  (e : ∀ j, Γ(F.source j,V.1))

theorem fullWordMap_read (p : ℕ) : ∀ a : Fin p → ι,
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V (F.wordWeight p a)
      ((F.wordMap p a).app V.1 (F.wordSection V.1 e p a)) =
      generatorWord (fullFamilyFrameGenerator X C f k V F e) p a := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let S := fullJetAlgebra X C f k
  let g := fullFamilyFrameGenerator X C f k V F e
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V
  induction p with
  | zero =>
    intro a
    have hc : 0 = F.wordWeight 0 a := by simp [HomogeneousFamily.wordWeight]
    exact (fullJetSection_cast X C f k V 0 (F.wordWeight 0 a) hc
      (S.one.app V.1 (1 : Γ(C.toScheme,V.1)))).trans
      ((fullJetSection_one X C f k V).trans (by simp [generatorWord]))
  | succ p ih =>
    intro a
    let t := fun j : Fin p => a j.succ
    let w := F.weight (a 0)
    let n := F.wordWeight p t
    have ht := tensorHom_tensorSections (F.arrow (a 0)) (F.wordMap p t) V.1
      (e (a 0)) (F.wordSection V.1 e p t)
    have hcast := fullJetSection_cast X C f k V (w+n) (F.wordWeight (p+1) a)
      (F.wordWeight_succ p a).symm
      ((S.mul w n).app V.1
        ((F.arrow (a 0) ⊗ₘ F.wordMap p t).app V.1
          (tensorSections (F.source (a 0)) (F.wordSource p t) V.1 (e (a 0)) (F.wordSection V.1 e p t))))
    have hread := hcast.trans ((congrArg (fun z => js (w+n) ((S.mul w n).app V.1 z)) ht).trans
      (fullJetSection_mul X C f k V w n _ _))
    refine hread.trans ?_
    change g (a 0) * js n ((F.wordMap p t).app V.1 (F.wordSection V.1 e p t)) = generatorWord g (p+1) a
    exact (congrArg (fun z => g (a 0) * z) (ih t)).trans
      (Fin.prod_univ_succ (fun j => g (a j))).symm

end
end RationalCurves.JetAlgebra
