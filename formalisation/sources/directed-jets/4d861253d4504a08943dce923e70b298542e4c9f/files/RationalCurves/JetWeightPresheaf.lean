import RationalCurves.JetWeightCocycle

/-! A presheaf on the basis of chart opens, extended by zero off this
basis before sheafification. Only the coordinate choices use choice. -/

open AlgebraicGeometry CategoryTheory Opposite Module
open scoped Classical
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {X : Scheme.{u}} {A B C : X.Opens} {J : Type v} {k r : ℕ} [NeZero k]

namespace WeightCocycle
variable {W : Weights k} {m : ℕ} {U : Charts X J} (D : WeightCocycle U W r m)

abbrev Value (U : Charts X J) (W : Weights k) (r m : ℕ) (A : X.Opens) :=
  PLift (Good U A) → W.space Γ(X,A) r m

def res (h : B ≤ A) : Value U W r m A →ₛₗ[restriction h] Value U W r m B where
  toFun s v := if u : Good U A then D.restrictPiece u v.down h (s ⟨u⟩) else 0
  map_add' s t := by
    funext e
    simp only [Pi.add_apply]
    split
    · exact map_add _ _ _
    · exact (add_zero _).symm
  map_smul' x s := by
    funext e
    simp only [Pi.smul_apply]
    split
    · exact map_smulₛₗ _ _ _
    · exact (smul_zero _).symm

theorem res_apply (h : B ≤ A) (s : Value U W r m A) (u : Good U A) (v : Good U B) :
    D.res h s ⟨v⟩ = D.restrictPiece u v h (s ⟨u⟩) := dif_pos u

theorem res_id (s : Value U W r m A) : D.res le_rfl s = s := by
  funext ⟨a⟩
  rw [D.res_apply le_rfl s a a,D.stay]

theorem res_comp (g : C ≤ B) (h : B ≤ A) (s : Value U W r m A) :
    D.res g (D.res h s) = D.res (g.trans h) s := by
  by_cases u : Good U A
  · funext ⟨w⟩
    rw [D.res_apply g _ (u.down h) w,D.res_apply h _ u (u.down h),
      D.res_apply _ _ u w]
    exact D.twice u (u.down h) w g h _
  · have hz {V : X.Opens} (a : V ≤ A) : D.res a s = 0 := funext fun _ => dif_neg u
    exact (congrArg (D.res g) (hz h)).trans
      ((D.res g).map_zero.trans (hz (g.trans h)).symm)

local instance (A : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj A) (Value U W r m A.unop) :=
  inferInstanceAs (Module Γ(X,A.unop) (Value U W r m A.unop))

private def sectionMap {A B : X.Opensᵒᵖ} (i : A ⟶ B) :
    ModuleCat.of _ (Value U W r m A.unop) ⟶
      (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
        (ModuleCat.of _ (Value U W r m B.unop)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
      (ModuleCat.of _ (Value U W r m B.unop)))
    { toFun := D.res i.unop.le
      map_add' := (D.res i.unop.le).map_add
      map_smul' := (D.res i.unop.le).map_smulₛₗ }

def system : X.PresheafOfModules where
  obj A := ModuleCat.of _ (Value U W r m A.unop)
  map i := D.sectionMap i
  map_id A := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact D.res_id s
  map_comp i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact (D.res_comp j.unop.le i.unop.le s).symm

def sheaf : X.Modules := associated D.system

def read (a : Good U A) : D.system.obj (op A) ≃ₗ[Γ(X,A)] W.space Γ(X,A) r m where
  toFun s := (show Value U W r m A from s) ⟨a⟩
  invFun v _ := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end WeightCocycle
end
end RationalCurves
