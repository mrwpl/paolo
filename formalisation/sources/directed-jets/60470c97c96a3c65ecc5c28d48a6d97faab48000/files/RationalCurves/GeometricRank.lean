import RationalCurves.SheafFrames
import Mathlib.LinearAlgebra.StdBasis
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.FiniteFrames
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.LocallyFreeRankBridge
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.ModulesPullbackRank
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.Stacks01b6

/-! Local bases over all smaller opens versus the intrinsic locally free
condition. The index type can be small even when the scheme is not. -/

open AlgebraicGeometry CategoryTheory Module
open AlgebraicGeometry.Scheme.Modules MiyaokaMori.DualPullback
universe u v w
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X Y : Scheme.{u}} {U A : X.Opens} {M : X.Modules} {d : ℕ}

def BundleFrame.reindex {I : Type v} {J : Type w} [Fintype I] [Fintype J]
    (b : BundleFrame M U I) (e : I ≃ J) : BundleFrame M U J where
  basis _ h := (b.basis _ h).reindex e
  compat a h j := by rw [Basis.reindex_apply, Basis.reindex_apply, b.compat]

section
variable {I : Type u} [Fintype I] {e : I → Γ(M,U)}

theorem BundleFrame.frame_on (b : BundleFrame M U I) : IsFrameOn M (b.basis U le_rfl) := by
  intro A a
  have hf : ⇑(frameMap M (b.basis U le_rfl) a) = ⇑(b.basis A a).equivFun.symm := by
    funext v
    simp only [frameMap_apply, b.compat le_rfl a, Basis.equivFun_symm_apply]
  rw [hf]
  exact LinearEquiv.bijective _

def BundleFrame.trivialize (b : BundleFrame M U I) :
    M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) I :=
  have := isIso_frameHom_of_isFrameOn M U _ b.frame_on
  (asIso (frameHom M U (b.basis U le_rfl))).symm

theorem basis_of_frame (h : IsFrameOn M e) (a : A ≤ U) (j : I) :
    ((Pi.basisFun Γ(X,A) I).map (frameEquiv h a)) j = M.res a (e j) := by
  classical
  rw [Basis.map_apply, Pi.basisFun_apply, frameEquiv_apply, frameMap_single]

def ofFrame (h : IsFrameOn M e) : BundleFrame M U I where
  basis A a := (Pi.basisFun Γ(X,A) I).map (frameEquiv h a)
  compat a f j := by rw [basis_of_frame, basis_of_frame, M.res_res]

theorem BundleFrame.rank (b : BundleFrame M U I) {x : X} (hx : x ∈ U) :
    rankAtStalk M x = Fintype.card I :=
  rankAtStalk_of_restrict_iso_free M U I
    (((restrictFunctorIsoPullback U.ι).app M).symm ≪≫ b.trivialize) x hx

end

theorem BundleRank.local_trivializations (b : BundleRank M d) :
    ∀ x : X, ∃ A : X.Opens, x ∈ A ∧ Nonempty
      (M.restrict A.ι ≅ SheafOfModules.free (R := A.toScheme.ringCatSheaf) (ULift.{u} (Fin d))) := by
  intro x
  obtain ⟨A,hx,⟨c⟩⟩ := b x
  exact ⟨A,hx,⟨(c.reindex Equiv.ulift.symm).trivialize⟩⟩

theorem BundleRank.lf (b : BundleRank M d) : M.IsLocallyFree :=
  isLocallyFree_of_localFrames M d b.local_trivializations

theorem BundleRank.ft (b : BundleRank M d) : M.IsFiniteType :=
  isFiniteType_of_localFrames M d b.local_trivializations

theorem BundleRank.stalk (b : BundleRank M d) (x : X) : rankAtStalk M x = d :=
  rankAtStalk_eq_of_localFrames M d b.local_trivializations x

theorem ofStalkRank [M.IsLocallyFree] [M.IsFiniteType]
    (h : ∀ x : X, rankAtStalk M x = d) : BundleRank M d := by
  intro x
  obtain ⟨A,I,hI,e,hx,he⟩ := MiyaokaMori.DualPullback.exists_frame M x
  have eq : Fintype.card I = Fintype.card (Fin d) := by
    rw [← (ofFrame he).rank hx, h x, Fintype.card_fin]
  exact ⟨A,hx,⟨(ofFrame he).reindex (Fintype.equivOfCardEq eq)⟩⟩

theorem bundleRank_iff : BundleRank M d ↔
    M.IsLocallyFree ∧ M.IsFiniteType ∧ ∀ x : X, rankAtStalk M x = d := by
  refine ⟨fun h => ⟨h.lf,h.ft,h.stalk⟩,?_⟩
  rintro ⟨h,h',hd⟩
  exact ofStalkRank hd

theorem BundleRank.pull (b : BundleRank M d) (f : Y ⟶ X) :
    BundleRank ((Scheme.Modules.pullback f).obj M) d := by
  have := b.lf
  have := b.ft
  obtain ⟨hl,h⟩ := isLocallyFree_pullback f M
  exact bundleRank_iff.mpr ⟨hl,isFiniteType_pullback f M,fun y => (h y).trans (b.stalk _)⟩

end
end RationalCurves
