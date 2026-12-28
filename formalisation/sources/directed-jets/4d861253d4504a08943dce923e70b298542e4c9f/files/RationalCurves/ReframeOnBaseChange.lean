import RationalCurves.TensorOnBaseChange

/-! Reframing the pulled tensor sheaf and the tensor sheaf of the
pulled line gives identical polynomial substitutions. -/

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

variable (g : IsFrame L V y) (b : A ≤ f ⁻¹ᵁ V)
open Jets

theorem chart_scale (t : W ≤ U) (v : W ≤ V) (z : Γ(X,W)) (e : L.res t x = z • L.res v y)
    (s : Γ(tensors L k r m,W)) :
    ((Weights.jet k).chart m (Copies.frame r h) t s).val =
      rescale z ((Weights.jet k).chart m (Copies.frame r g) v s).val := by
  have l := (Weights.jet k).chart_change m (Copies.frame r g) (Copies.frame r h) v t s
  rw [Copies.matrix r g t v z h e] at l
  rw [l,Weights.pull_val,Copies.scalar_substitution]

theorem pulled_change (w : A ≤ f ⁻¹ᵁ (U ⊓ V)) (z : Γ(X,U ⊓ V))
    (e : L.res inf_le_left x = z • L.res inf_le_right y)
    (s : Γ(pulled L k r m f,A)) :
    (pulledChart k r m h f a s).val = rescale ((f.appLE (U ⊓ V) A w).hom z)
      (pulledChart k r m g f b s).val := by
  let G := ((basisT k r m h).pullFrame f).basis A a
  have on_basis (j : Fin ((Weights.jet k).count r m)) :
      (pulledChart k r m h f a (G j)).val = rescale ((f.appLE (U ⊓ V) A w).hom z)
        (pulledChart k r m g f b (G j)).val := by
    let H := (basisT k r m h).basis (U ⊓ V) inf_le_left
    have ej : G j = pullbackSectionsOn f (tensors L k r m) (U ⊓ V) A w (H j) :=
      (pulled_base k r m h f a inf_le_left w j).symm
    rw [ej,scalar_extension k r m h f a inf_le_left w,scalar_extension k r m g f b inf_le_right w]
    exact (congrArg (MvPolynomial.map (f.appLE (U ⊓ V) A w).hom)
      (chart_scale k r m h g inf_le_left inf_le_right z e (H j))).trans (rescale_map _ _ _)
  let u := rescalePiece (k := k) (I := Fin r) ((f.appLE (U ⊓ V) A w).hom z) m
  have ee : (pulledChart k r m h f a).toLinearMap =
      u.comp (pulledChart k r m g f b).toLinearMap := by
    apply G.ext
    intro j
    exact Subtype.ext (on_basis j)
  exact congrArg Subtype.val (DFunLike.congr_fun ee s)

abbrev transfer := Cone.frame_on L (g := f) (le_refl (f ⁻¹ᵁ U)) h

def localBase :
    Γ(pulled L k r m f,A) ≃ₗ[Γ(C,A)] Γ(tensors ((Scheme.Modules.pullback f).obj L) k r m,A) :=
  (pulledChart k r m h f a).trans ((Weights.jet k).chart m
    (Copies.frame r (transfer h f)) a).symm

theorem localBase_coordinates (s : Γ(pulled L k r m f,A)) :
    (Weights.jet k).chart m (Copies.frame r (transfer h f)) a (localBase k r m h f a s) =
      pulledChart k r m h f a s :=
  LinearEquiv.apply_symm_apply _ _

theorem localBase_change :
    localBase k r m h f a = localBase k r m g f b := by
  let w : A ≤ f ⁻¹ᵁ (U ⊓ V) := le_inf a b
  let z := g.coord (inf_le_right : U ⊓ V ≤ V) (L.res inf_le_left x)
  have ez : L.res inf_le_left x = z • L.res inf_le_right y := (g.coord_smul_frame _ _).symm
  have e : ((Scheme.Modules.pullback f).obj L).res a
        (pullbackSectionsOn f L U _ (le_refl (f ⁻¹ᵁ U)) x) =
      (f.appLE _ A w).hom z • ((Scheme.Modules.pullback f).obj L).res b
        (pullbackSectionsOn f L V _ (le_refl (f ⁻¹ᵁ V)) y) := by
    refine (pullbackSectionsOn_restrict f L le_rfl w inf_le_left a x).trans ?_
    refine Eq.trans ?_ (congrArg (fun q => (f.appLE _ A w).hom z • q)
      (pullbackSectionsOn_restrict f L le_rfl w inf_le_right b y).symm)
    exact (congrArg (pullbackSectionsOn f L _ _ w) ez).trans (pullbackSectionsOn_smul_native ..)
  apply LinearEquiv.ext
  intro s
  apply ((Weights.jet k).chart m (Copies.frame r (transfer h f)) a).injective
  rw [localBase_coordinates]
  apply Subtype.ext
  rw [chart_scale k r m (transfer h f) (transfer g f) a b _ e,localBase_coordinates]
  exact pulled_change k r m h f a g b w z ez s

end
end RationalCurves.Ambient
