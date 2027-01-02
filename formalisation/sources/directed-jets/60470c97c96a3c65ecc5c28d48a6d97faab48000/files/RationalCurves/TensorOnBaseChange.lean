import RationalCurves.AmbientGradedSheaf
import RationalCurves.SectionPullFrame

/-! Use the actual pulled bases of weighted monomials. Their
coordinates act by extension of the coefficients, also for a
non-flat map to the base variety. -/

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

abbrev basisT := (Weights.jet k).weightedFrame m (Copies.frame r h)
abbrev pulled (L : X.Modules) (k : ℕ) [NeZero k] (r m : ℕ) (f : C ⟶ X) :=
  (Scheme.Modules.pullback f).obj (tensors L k r m)

theorem chart_on_basis (e : W ≤ U) (j : Fin ((Weights.jet k).count r m)) :
    (Weights.jet k).chart m (Copies.frame r h) e ((basisT k r m h).basis W e j) =
      (Weights.jet k).monomialFrame m Γ(X,W) r j := by
  simp only [basisT,Weights.weightedFrame,Basis.map_apply,Weights.chart,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

def pulledChart :
    Γ(pulled L k r m f,A) ≃ₗ[Γ(C,A)] (Weights.jet k).space Γ(C,A) r m :=
  (((basisT k r m h).pullFrame f).basis A a).equiv
    ((Weights.jet k).monomialFrame m Γ(C,A) r) (Equiv.refl _)

theorem pulledChart_basis (j : Fin ((Weights.jet k).count r m)) :
    pulledChart k r m h f a (((basisT k r m h).pullFrame f).basis A a j) =
      (Weights.jet k).monomialFrame m Γ(C,A) r j :=
  Basis.equiv_apply _ _ _ _

theorem pulled_base (e : W ≤ U) (b : A ≤ f ⁻¹ᵁ W) (j : Fin ((Weights.jet k).count r m)) :
    pullbackSectionsOn f (tensors L k r m) W A b ((basisT k r m h).basis W e j) =
      ((basisT k r m h).pullFrame f).basis A a j := by
  rw [BundleFrame.pullFrame_basis,← (basisT k r m h).compat le_rfl e j]
  exact (pullbackSectionsOn_restrict f _ a b e le_rfl _).symm.trans
    (Scheme.Modules.res_self _ _)

theorem scalar_extension (e : W ≤ U) (b : A ≤ f ⁻¹ᵁ W) (s : Γ(tensors L k r m,W)) :
    pulledChart k r m h f a (pullbackSectionsOn f (tensors L k r m) W A b s) =
      (Weights.jet k).restrictPolynomial (f.appLE W A b).hom m r
        ((Weights.jet k).chart m (Copies.frame r h) e s) := by
  let σ := (f.appLE W A b).hom
  let D : Γ(tensors L k r m,W) →ₛₗ[σ] (Weights.jet k).space Γ(C,A) r m :=
    { toFun := fun v => pulledChart k r m h f a (pullbackSectionsOn f (tensors L k r m) W A b v)
      map_add' := by intros; rw [map_add,map_add]
      map_smul' := by intros; rw [pullbackSectionsOn_smul_native, _root_.map_smul] }
  let E : Γ(tensors L k r m,W) →ₛₗ[σ] (Weights.jet k).space Γ(C,A) r m :=
    ((Weights.jet k).restrictPolynomial σ m r).comp
       ((Weights.jet k).chart m (Copies.frame r h) e).toLinearMap
  suffices D = E from DFunLike.congr_fun this s
  apply ((basisT k r m h).basis W e).ext
  intro j
  let v := (basisT k r m h).basis W e j
  change pulledChart k r m h f a (pullbackSectionsOn f (tensors L k r m) W A b v) =
    (Weights.jet k).restrictPolynomial σ m r ((Weights.jet k).chart m (Copies.frame r h) e v)
  unfold v
  rw [pulled_base k r m h f a e b,pulledChart_basis,chart_on_basis,Weights.restrictMonomialFrame]

theorem pulled_res (b : B ≤ A) (s : Γ(pulled L k r m f,A)) :
    pulledChart k r m h f (b.trans a) ((pulled L k r m f).res b s) =
      (Weights.jet k).restrictPolynomial (restriction b) m r (pulledChart k r m h f a s) := by
  rw [← (((basisT k r m h).pullFrame f).basis A a).sum_repr s]
  let G := ((basisT k r m h).pullFrame f).basis A a
  change pulledChart k r m h f (b.trans a) (sectionRes (pulled L k r m f) b
    (∑ j, G.repr s j • G j)) = _
  unfold G
  simp only [map_sum,map_smulₛₗ,_root_.map_smul,pulledChart_basis,Weights.restrictMonomialFrame]
  apply Finset.sum_congr rfl
  intro j _
  rw [show sectionRes (pulled L k r m f) b (((basisT k r m h).pullFrame f).basis A a j) = _
    from ((basisT k r m h).pullFrame f).compat a b j, pulledChart_basis]
  rfl

end
end RationalCurves.Ambient
