import RationalCurves.TensorOnOpens
import RationalCurves.LocalSheafification

/-!
# The sheaf of weighted tensors for arbitrary positive weights

Use the basis of opens carrying frames of rank r. The auxiliary presheaf
extends from this downward-closed basis by the zero module outside it.
This is the function module from the proposition that a frame exists,
not a choice of frame in the definition of its elements. On the basis,
evaluation is an equivalence. Sheafification will supply the sections
on arbitrary opens.
-/

open CategoryTheory Opposite AlgebraicGeometry Module
open scoped Classical
universe u
namespace RationalCurves.Weights
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {U A B C : X.Opens} {k : ℕ} [NeZero k] (W : Weights k)
  (M : X.Modules) (r m : ℕ)

abbrev localExtension (A : X.Opens) := PLift (RankOn M A r) → W.localSum M m A

def extensionRes (h : B ≤ A) : W.localExtension M r m A →ₛₗ[restriction (X := X) h]
    W.localExtension M r m B where
  toFun s _ := if a : RankOn M A r then W.sumRes m a h (s ⟨a⟩) else 0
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

theorem extension_apply (h : B ≤ A) (s : W.localExtension M r m A) (a : RankOn M A r)
    (b : RankOn M B r) : W.extensionRes M r m h s ⟨b⟩ = W.sumRes m a h (s ⟨a⟩) :=
  dif_pos a

theorem extension_id (s : W.localExtension M r m A) :
    W.extensionRes M r m le_rfl s = s := by
  funext ⟨a⟩
  rw [W.extension_apply M r m le_rfl s a a, W.sumRes_id]

theorem extension_comp (g : C ≤ B) (h : B ≤ A) (s : W.localExtension M r m A) :
    W.extensionRes M r m g (W.extensionRes M r m h s) =
      W.extensionRes M r m (g.trans h) s := by
  by_cases a : RankOn M A r
  · funext ⟨c⟩
    rw [W.extension_apply M r m g _ (a.mono h) c, W.extension_apply M r m h _ a (a.mono h),
      W.extension_apply M r m _ _ a c]
    exact W.sumRes_comp m a g h _
  · have hz {D : X.Opens} (k : D ≤ A) : W.extensionRes M r m k s = 0 :=
      funext fun _ => dif_neg a
    exact (congrArg (W.extensionRes M r m g) (hz h)).trans
      ((W.extensionRes M r m g).map_zero.trans (hz (g.trans h)).symm)

local instance (A : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj A) (W.localExtension M r m A.unop) :=
  inferInstanceAs (Module Γ(X,A.unop) (W.localExtension M r m A.unop))

private def extensionMap {A B : X.Opensᵒᵖ} (i : A ⟶ B) :
    ModuleCat.of _ (W.localExtension M r m A.unop) ⟶
      (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
        (ModuleCat.of _ (W.localExtension M r m B.unop)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
      (ModuleCat.of _ (W.localExtension M r m B.unop)))
    { toFun := W.extensionRes M r m i.unop.le
      map_add' := (W.extensionRes M r m i.unop.le).map_add
      map_smul' := (W.extensionRes M r m i.unop.le).map_smulₛₗ }

def tensorPresheaf : X.PresheafOfModules where
  obj A := ModuleCat.of _ (W.localExtension M r m A.unop)
  map i := W.extensionMap M r m i
  map_id A := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact W.extension_id M r m s
  map_comp i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact (W.extension_comp M r m j.unop.le i.unop.le s).symm

def weightedSheaf : X.Modules := associated (W.tensorPresheaf M r m)

variable {M r}

def evaluate (a : RankOn M A r) :
    (W.tensorPresheaf M r m).obj (op A) ≃ₗ[Γ(X,A)] W.localSum M m A where
  toFun s := (show W.localExtension M r m A from s) ⟨a⟩
  invFun v _ := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def polynomialCoordinates (b : BundleFrame M U (Fin r)) :
    LocalCoordinates (W.tensorPresheaf M r m) U (W.Mon r m) where
  coord A a :=
    (W.evaluate m ⟨b.restrict a⟩).trans
      ((W.tensorEquiv m (b.basis A a)).trans (W.monomialBasis Γ(X,A) r m).equivFun)
  compat a h s i := by
    rename_i A B
    let t : W.localExtension M r m A := s
    let x := t ⟨⟨b.restrict a⟩⟩
    have eq : W.tensorEquiv m (b.basis B (h.trans a))
        (W.extensionRes M r m h t ⟨⟨b.restrict (h.trans a)⟩⟩) =
      W.restrictPolynomial (restriction (X := X) h) m r (W.tensorEquiv m (b.basis A a) x) := by
      refine Eq.trans (congrArg (W.tensorEquiv m (b.basis B (h.trans a)))
        (W.extension_apply M r m h t ⟨b.restrict a⟩ ⟨b.restrict (h.trans a)⟩)) ?_
      exact Subtype.ext (W.sumRes_map m ⟨b.restrict a⟩ h b a x)
    exact (congrArg (fun y => (W.monomialBasis Γ(X,B) r m).repr y i) eq).trans
      (W.restrictPolynomial_repr (restriction (X := X) h) m (W.tensorEquiv m (b.basis A a) x) i)

end
end RationalCurves.Weights
