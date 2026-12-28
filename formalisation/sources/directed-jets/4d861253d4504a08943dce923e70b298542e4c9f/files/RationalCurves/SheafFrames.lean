import RationalCurves.CoefficientRestriction
import RationalCurves.WeightedFrames
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.ModuleSheafFrame

/-! Frames of vector bundles in the category of module sheaves.
We keep the maps on all subopens, including nonaffine ones. -/

open AlgebraicGeometry CategoryTheory Module Opposite
universe u v
namespace RationalCurves
noncomputable section

variable {X : Scheme.{u}} {A B C U : X.Opens} (M : X.Modules)
  {I : Type v} [Fintype I]

def sectionRes (h : B ≤ A) : Γ(M,A) →ₛₗ[restriction (X := X) h] Γ(M,B) where
  toFun x := M.res h x
  map_add' x y := map_add (M.presheaf.map (homOfLE h).op).hom x y
  map_smul' a x := M.res_smul h a x

theorem ring_res_res (g : C ≤ B) (h : B ≤ A) :
    (restriction (X := X) g).comp (restriction (X := X) h) =
      restriction (X := X) (g.trans h) := by
  unfold restriction
  rw [show (homOfLE (g.trans h)).op = (homOfLE h).op ≫ (homOfLE g).op from rfl,
    X.presheaf.map_comp]
  rfl

theorem ring_res_id (A : X.Opens) :
    restriction (X := X) (le_refl A) = RingHom.id _ := by
  unfold restriction
  rw [show (homOfLE (le_refl A)).op = 𝟙 (op A) from rfl, X.presheaf.map_id]
  rfl

structure BundleFrame (U : X.Opens) (I : Type v) where
  basis : ∀ (V : X.Opens), V ≤ U → Basis I Γ(X,V) Γ(M,V)
  compat : ∀ {A B : X.Opens} (a : A ≤ U) (h : B ≤ A) i,
    M.res h (basis A a i) = basis B (h.trans a) i

def RankOn (U : X.Opens) (r : ℕ) : Prop := Nonempty (BundleFrame M U (Fin r))

def BundleRank (r : ℕ) : Prop := ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ RankOn M U r

variable {M}

def BundleFrame.restrict (b : BundleFrame M U I) (a : A ≤ U) : BundleFrame M A I where
  basis V h := b.basis V (h.trans a)
  compat h g i := b.compat (h.trans a) g i

theorem RankOn.mono {r : ℕ} (e : RankOn M U r) (a : A ≤ U) : RankOn M A r :=
  e.map fun b => b.restrict a

theorem BundleFrame.coordinates (b : BundleFrame M U I) (a : A ≤ U) (h : B ≤ A)
    (x : Γ(M,A)) (i : I) :
    (b.basis _ (h.trans a)).repr (M.res h x) i =
      restriction (X := X) h ((b.basis A a).repr x i) :=
  Weights.restrict_repr _ _ _ (sectionRes M h) (b.compat a h) x i

theorem BundleFrame.transitions [DecidableEq I] (b : BundleFrame M U I)
    {V : X.Opens} (c : BundleFrame M V I) (a : A ≤ U) (d : A ≤ V) (h : B ≤ A) :
    (b.basis _ (h.trans a)).toMatrix (c.basis _ (h.trans d)) =
      (restriction (X := X) h).mapMatrix ((b.basis _ a).toMatrix (c.basis _ d)) := by
  ext i j
  rw [Basis.toMatrix_apply, ← c.compat d h j]
  exact b.coordinates a h _ i

end
end RationalCurves
