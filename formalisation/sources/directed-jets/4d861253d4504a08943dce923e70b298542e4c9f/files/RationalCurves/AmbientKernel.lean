import RationalCurves.AnnihilatorSheaf
import MiyaokaMori.AlgebraicGeometry.Modules.OmegaOpenImmersionSquare
import MiyaokaMori.AlgebraicGeometry.Modules.Basic.ModulesSectionsLimits

/-! Version 13, lines 149–172. The actual ambient differential restricted
to the distribution. The kernel is taken on the ambient scheme. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Y P S : Scheme.{u}} (p : P ⟶ S) (q : Y ⟶ S) (j : Y ⟶ P) (hj : j ≫ p = q)
  {V : Y.Modules} (i : V ⟶ dualSheaf (Omega q))

def differential : Omega p ⟶ (pushforward j).obj (Omega q) :=
  Omega.squareToPushforward p q j (𝟙 S) (by rw [hj, Category.comp_id])

def restrictCovectors : Omega p ⟶ (pushforward j).obj (dualSheaf V) :=
  differential p q j hj ≫ (pushforward j).map (transpose i)

def ambientKernel : P.Modules := kernel (restrictCovectors p q j hj i)

def generatorsMap : ambientKernel p q j hj i ⟶ Omega p := kernel.ι _

theorem restriction_zero (A : P.Opens) (s : Γ(Omega p,A)) :
    (restrictCovectors p q j hj i).app A s = 0 ↔
      ∀ (B : Y.Opens) (h : B ≤ j ⁻¹ᵁ A) (v : Γ(V,B)),
        dualPair (i.app B v) le_rfl
          ((Omega q).res h ((differential p q j hj).app A s)) = 0 :=
  transpose_zero_iff i (A := j ⁻¹ᵁ A) _

theorem kernel_sections (A : P.Opens) (s : Γ(Omega p,A)) :
    (∃ t : Γ(ambientKernel p q j hj i,A), (generatorsMap p q j hj i).app A t = s) ↔
      ∀ (B : Y.Opens) (h : B ≤ j ⁻¹ᵁ A) (v : Γ(V,B)),
        dualPair (i.app B v) le_rfl
          ((Omega q).res h ((differential p q j hj).app A s)) = 0 := by
  rw [← restriction_zero]
  constructor
  · rintro ⟨t,rfl⟩
    unfold generatorsMap
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, kernel.condition]
    rfl
  exact sections_kernel_exists _ _ _

theorem restrict_d (A : P.Opens) (f : Γ(P,A)) (B : Y.Opens) (h : B ≤ j ⁻¹ᵁ A)
    (v : Γ(V,B)) :
    dualPair ((restrictCovectors p q j hj i).app A
      ((Omega.homEquivDerivation p (Omega p) (𝟙 _)).d (X := op A) f)) h v =
      dualPair (i.app B v) le_rfl ((Omega q).res h
        ((Omega.homEquivDerivation q (Omega q) (𝟙 _)).d (X := op (j ⁻¹ᵁ A)) ((j.app A).hom f))) := by
  have hd := Omega.squareToPushforward_app_d p q j (𝟙 S) (by rw [hj, Category.comp_id]) A f
  exact congrArg (fun x : Γ(Omega q,j ⁻¹ᵁ A) =>
    dualPair (i.app B v) le_rfl ((Omega q).res h x)) hd

end
end RationalCurves.Pfaffian
