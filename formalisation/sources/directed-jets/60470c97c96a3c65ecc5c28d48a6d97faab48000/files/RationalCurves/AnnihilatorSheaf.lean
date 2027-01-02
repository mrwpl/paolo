import RationalCurves.SheafFrames
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualSheaf

/-! Restricting covectors to a subsheaf of the dual.
Use all smaller opens, so no surjectivity on global sections is required. -/

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {T V F H : X.Modules} {A B : X.Opens}

theorem res_apply (i : F ⟶ H) (h : B ≤ A) (x : Γ(F,A)) :
    i.app B (F.res h x) = H.res h (i.app A x) :=
  PresheafOfModules.naturality_apply i.val (homOfLE h).op x

variable (i : V ⟶ dualSheaf T)

def pair (s : Γ(T,A)) : Γ(V,A) →ₗ[Γ(X,A)] Γ(X,A) where
  toFun v := dualPair (i.app A v) le_rfl s
  map_add' x y := by rw [map_add, dualPair_add]
  map_smul' r x := by
    rw [Scheme.Modules.Hom.app_smul, dualPair_smul]
    change restriction (X := X) (le_refl A) r * _ = r * _
    rw [ring_res_id]
    rfl

theorem pair_res (h : B ≤ A) (s : Γ(T,A)) (v : Γ(V,A)) :
    pair i (T.res h s) (V.res h v) = restriction (X := X) h (pair i s v) := by
  change dualPair (i.app B (V.res h v)) le_rfl (T.res h s) = _
  rw [res_apply, dualPair_res_left]
  exact dualPair_res (i.app A v) h le_rfl s

def transposeSection (s : Γ(T,A)) : Γ(dualSheaf V,A) :=
  (dualSheafSections V A).symm
    ⟨fun W => pair i (T.res W.hom.le s), by
      intro W Z f v
      change pair i (T.res W.hom.le s) (V.res f.left.le v) =
        restriction (X := X) f.left.le (pair i (T.res Z.hom.le s) v)
      rw [← pair_res, T.res_res]⟩

theorem transpose_eval (s : Γ(T,A)) (h : B ≤ A) (v : Γ(V,B)) :
    dualPair (transposeSection i s) h v = dualPair (i.app B v) le_rfl (T.res h s) := rfl

def transposeLinear (A : X.Opens) : Γ(T,A) →ₗ[Γ(X,A)] Γ(dualSheaf V,A) where
  toFun := transposeSection i
  map_add' s t := by
    apply dualSheaf_ext
    intro B h
    apply LinearMap.ext
    intro v
    have ht : T.res h (s+t) = T.res h s + T.res h t := (sectionRes T h).map_add _ _
    rw [dualPair_add, transpose_eval, transpose_eval, transpose_eval, ht, map_add]
  map_smul' r s := by
    apply dualSheaf_ext
    intro B h
    apply LinearMap.ext
    intro v
    rw [dualPair_smul, transpose_eval, transpose_eval, T.res_smul, _root_.map_smul, smul_eq_mul]
    rfl

def transpose : T ⟶ dualSheaf V where
  val := {
    app := fun A => ModuleCat.ofHom (transposeLinear i A.unop)
    naturality := by
      intro A B f
      ext s
      change transposeSection i (T.res f.unop.le s) =
        (dualSheaf V).res f.unop.le (transposeSection i s)
      apply dualSheaf_ext
      intro C g
      apply LinearMap.ext
      intro v
      rw [dualPair_res_left, transpose_eval, transpose_eval, T.res_res] }

theorem transpose_zero_iff (s : Γ(T,A)) :
    (transpose i).app A s = 0 ↔
      ∀ (B : X.Opens) (h : B ≤ A) (v : Γ(V,B)), dualPair (i.app B v) le_rfl (T.res h s) = 0 := by
  change transposeSection i s = 0 ↔ _
  constructor
  · intro hs B h v
    rw [← transpose_eval, hs]
    rfl
  intro hv
  apply dualSheaf_ext
  intro B h
  apply LinearMap.ext
  intro v
  exact hv B h v

end
end RationalCurves.Pfaffian
