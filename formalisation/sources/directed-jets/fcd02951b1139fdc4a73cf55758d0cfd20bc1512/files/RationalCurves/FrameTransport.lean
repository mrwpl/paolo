import RationalCurves.BundlePoints
import RationalCurves.AffineTestPoints

/-! Points in an affine frame of the base, their coordinate functions
and compatibility with maps of test rings. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open MiyaokaMori.DualPullback
open CategoryTheory.Limits
variable {X Y W : Scheme.{u}} (L : X.Modules) [L.IsLineBundle]
  {U : X.Opens} {V : W.Opens} {e : Γ(L,U)}

open AffinePoint

abbrev toGlobal {R : Type u} [CommRing R] := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

theorem toGlobal_inj {R : Type u} [CommRing R] :
    Function.Injective (toGlobal (R := R)) :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).1

theorem toGlobal_point {R : Type u} [CommRing R] (h : IsAffineOpen U) (α : Γ(X,U) →+* R)
    (x : Γ(X,U)) : toGlobal (α x) = ((point h α).appLE U ⊤ (lands h α)).hom x := by
  exact (congrArg toGlobal (DFunLike.congr_fun (read_point h α) x)).symm.trans
    ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id
      (((point h α).appLE U ⊤ (lands h α)).hom x)))

variable (h : IsAffineOpen U) (v : Γ(L,U)) {R : Type u} [CommRing R] {N : ℕ}
  (α : Γ(X,U) →+* R) (x : Fin (N+1) → R)

def vector := pointOf L (point h α) (fun j => toGlobal (x j) •
  pullbackSectionsOn (point h α) L U ⊤ (lands h α) v)

theorem vector_over :
    (vector L h v α x).left ≫ (tot L N).hom = point h α := Over.w _

theorem vector_entry (j : Fin (N+1)) :
    entry L (point h α) (vector L h v α x) j =
      toGlobal (x j) • pullbackSectionsOn (point h α) L U ⊤ (lands h α) v :=
  entry_pointOf _ _ _ _

theorem vector_inj (hv : IsFrame L U v) :
    Function.Injective (fun x : Fin (N+1) → R => (vector L h v α x).left) := by
  intro x y e'
  have eq : vector L h v α x = vector L h v α y := Over.OverMorphism.ext e'
  have hi := (frame_on L (lands h α) hv ⊤ le_rfl).1
  rw [res_self] at hi
  funext j
  apply toGlobal_inj
  apply hi
  exact (vector_entry L h v α x j).symm.trans (by rw [eq,vector_entry])

end Cone
end
end RationalCurves
