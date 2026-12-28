import RationalCurves.TotalSliceCost
import MiyaokaMori.AlgebraicGeometry.Modules.Stacks0892_TensorPowIsos

/-! Passing to or from a positive tensor power preserves ampleness,
directly from the affine nonvanishing charts. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable {X : Scheme.{u}} (A : X.Modules) [A.IsLineBundle] (m : ℕ) (hm : 0 < m)

include hm in
theorem ample_power (h : IsAmple A) : IsAmple (tensorPow A m) := by
  refine ⟨h.1,fun x => ?_⟩
  obtain ⟨n,hn,s,hx,ha⟩ := h.2 x
  let e := tensorPowMulIso A n m ≪≫ eqToIso (congrArg (tensorPow A) (Nat.mul_comm n m)) ≪≫
    (tensorPowMulIso A m n).symm
  refine ⟨n,hn,e.hom.app ⊤ (tensorPowSection s m),?_,?_⟩ <;>
    rw [nonvanishingLocus_iso,nonvanishingLocus_tensorPowSection _ _ hm]
  · exact hx
  · exact ha

include hm in
theorem ample_root (h : IsAmple (tensorPow A m)) : IsAmple A := by
  refine ⟨h.1,fun x => ?_⟩
  obtain ⟨n,hn,s,hx,ha⟩ := h.2 x
  let e := tensorPowMulIso A m n
  refine ⟨m*n,Nat.mul_pos hm hn,e.hom.app ⊤ s,?_,?_⟩
  · rwa [nonvanishingLocus_iso]
  · rwa [nonvanishingLocus_iso]

theorem common_power (B : X.Modules) [B.IsLineBundle] (ha : IsAmple A) (hb : IsAmple B) :
    ∃ n : ℕ, 0 < n ∧ Free (tensorPow A n) ∧ Free (tensorPow B n) := by
  obtain ⟨p,hp,fp⟩ := ample_free ha
  obtain ⟨q,hq,fq⟩ := ample_free hb
  refine ⟨p*q,Nat.mul_pos hp hq,fun x => ?_,fun x => ?_⟩
  · obtain ⟨s,h⟩ := fp.pow q hq x
    exact ⟨(tensorPowMulIso A p q).hom.app ⊤ s,by rwa [nonvanishingLocus_iso]⟩
  · obtain ⟨s,h⟩ := fq.pow p hp x
    let e := tensorPowMulIso B q p ≪≫ eqToIso (congrArg (tensorPow B) (Nat.mul_comm q p))
    exact ⟨e.hom.app ⊤ s,by rwa [nonvanishingLocus_iso]⟩

end
end RationalCurves.Positivity
