import RationalCurves.ReframeOnBaseChange
import RationalCurves.AmbientGradedEquations

/-! The ambient graded sheaf on the test curve is the pullback
of the weighted tensor sheaf on the original variety. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {X C : Scheme.{u}} {L : X.Modules} [L.IsLineBundle] (k : ℕ) [NeZero k] (r : ℕ)
  [NeZero r] (m : ℕ) {U V W : X.Opens} {A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (f : C ⟶ X) (a : A ≤ f ⁻¹ᵁ U)

theorem localBase_res (t : B ≤ A) (s : Γ(pulled L k r m f,A)) :
    localBase k r m h f (t.trans a) ((pulled L k r m f).res t s) =
      (tensors ((Scheme.Modules.pullback f).obj L) k r m).res t (localBase k r m h f a s) := by
  apply ((Weights.jet k).chart m (Copies.frame r (transfer h f)) (t.trans a)).injective
  rw [localBase_coordinates,Weights.chart_res,localBase_coordinates,pulled_res k r m h f a t s]

structure FromFrame (L : X.Modules) (f : C ⟶ X) (A : C.Opens) where
  domain : X.Opens
  vec : Γ(L,domain)
  frame : IsFrame L domain vec
  inside : A ≤ f ⁻¹ᵁ domain

variable (L)

def pullBasis :
    BasisIso (pulled L k r m f) (tensors ((Scheme.Modules.pullback f).obj L) k r m) where
  good A := Nonempty (FromFrame L f A)
  cover {A} {p} hp := by
    obtain ⟨V,hv,v,h⟩ := Scheme.Modules.exists_frame L (f p)
    exact ⟨A ⊓ f ⁻¹ᵁ V,⟨hp,hv⟩,inf_le_left,⟨⟨V,v,h,inf_le_right⟩⟩⟩
  linear A b := localBase k r m b.some.frame f b.some.inside
  comm a b h s := by
    rw [localBase_change k r m b.some.frame f b.some.inside a.some.frame (h.trans a.some.inside)]
    exact localBase_res k r m a.some.frame f a.some.inside h s

def pullTensors : pulled L k r m f ≅ tensors ((Scheme.Modules.pullback f).obj L) k r m :=
  (pullBasis L k r m f).iso

def identify : pulled L k r m f ≅ (algebra ((Scheme.Modules.pullback f).obj L) k r).part m :=
  pullTensors L k r m f ≪≫ tensorIso _ k r m

variable {L}

theorem pullTensors_app (s : Γ(pulled L k r m f,A)) :
    (pullTensors L k r m f).hom.app A s = localBase k r m h f a s := by
  let b : Nonempty (FromFrame L f A) := ⟨⟨U,x,h,a⟩⟩
  refine ((pullBasis L k r m f).iso_on b s).trans ?_
  exact DFunLike.congr_fun (localBase_change k r m b.some.frame f b.some.inside h a) s

theorem identify_coordinates (ha : IsAffineOpen A) (s : Γ(pulled L k r m f,A)) :
    localPoly k r (transfer h f) a ha
      ((algebra ((Scheme.Modules.pullback f).obj L) k r).ofPiece A m
        ((identify L k r m f).hom.app A s)) = (pulledChart k r m h f a s).val := by
  have H := tensorIso_coordinates k r m (transfer h f) a ha ((pullTensors L k r m f).hom.app A s)
  exact H.trans (by rw [pullTensors_app k r m h f a,localBase_coordinates])

end
end RationalCurves.Ambient
