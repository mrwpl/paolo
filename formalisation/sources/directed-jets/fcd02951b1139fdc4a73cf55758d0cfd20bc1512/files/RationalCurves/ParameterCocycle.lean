import RationalCurves.ConeChanges

/-! Functoriality of the actual substitutions on all subopens. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}

open Jets

namespace Data.Param
variable {d} {k : ℕ} (P Q : d.Param n r k) {Y : Scheme.{u}} (l : Y ⟶ X)
    {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base) (b : A ≤ l ⁻¹ᵁ Q.patch.c.base)

theorem change_id : P.change P l a a = AlgHom.id _ _ := by
  apply (P.change_spec P l a a).unique P.generates
  rw [scale,Chart.factor_id]
  exact Transports.self _ _

theorem change_comp (T : d.Param n r k) (t : A ≤ l ⁻¹ᵁ T.patch.c.base) :
    (P.change Q l a b).comp (Q.change T l b t) = P.change T l a t := by
  have h := (P.change_spec Q l a b).comp (Q.change_spec T l b t)
  rw [scale,scale,Chart.factor_mul] at h
  exact h.unique T.generates (P.change_spec T l a t)

theorem coeffs_res {B : Y.Opens} (h : B ≤ A) :
    (restriction h).comp (P.coeffs l a) = P.coeffs l (h.trans a) :=
  RingHom.ext fun _ => ConcreteCategory.congr_hom (Scheme.Hom.appLE_map l a (homOfLE h).op) _

theorem change_res {B : Y.Opens} (h : B ≤ A) (p : Parameters k (Fin (r+1)) Γ(Y,A)) :
    MvPolynomial.map (restriction h) (P.change Q l a b p) =
      P.change Q l (h.trans a) (h.trans b) (MvPolynomial.map (restriction h) p) := by
  apply (P.change_spec Q l a b).naturality Q.generates
  rw [coeffs_res,coeffs_res,scale,Chart.factor_res]
  exact P.change_spec Q l _ _

end Data.Param
end Cone
end
end RationalCurves
