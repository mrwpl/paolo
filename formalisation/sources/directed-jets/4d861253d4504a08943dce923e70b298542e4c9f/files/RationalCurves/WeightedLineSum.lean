import RationalCurves.AmbientBlocks
import RationalCurves.ScalarFrameMatrix
import RationalCurves.PolynomialSheafChart
import RationalCurves.GlueComparisons

/-! The scalar-transition sheaf is the intrinsic weighted tensor
sheaf on a finite direct sum. -/

open AlgebraicGeometry CategoryTheory Opposite Module
open scoped Classical
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {X : Scheme.{u}} {A B C : X.Opens} {J : Type v} {k r : ℕ} [NeZero k]
open AlgebraicGeometry.Scheme.Modules
namespace ScalarChanges
variable {U : Charts X J} {L : X.Modules} (Z : ScalarChanges U)

structure Presents (Z : ScalarChanges U) (L : X.Modules) where
  sectionOf : ∀ i, Γ(L,U.domain i)
  trivial : ∀ i, IsFrame L (U.domain i) (sectionOf i)
  factor : ∀ i j {A} (a : A ≤ U.domain i) (b : A ≤ U.domain j),
    L.res a (sectionOf i) = Z.factor i j a b • L.res b (sectionOf j)

namespace Presents
variable {Z} (F : Z.Presents L) (k : ℕ) [NeZero k] (r m : ℕ) (i j : J)
   (a : A ≤ U.domain i) (b : A ≤ U.domain j)

def polynomial :
    Γ((Weights.jet k).weightedSheaf (copies L r) r m,A) ≃ₗ[Γ(X,A)]
      (Weights.jet k).space Γ(X,A) r m :=
  (Weights.jet k).chart m (Copies.frame r (F.trivial i)) a

theorem change (s : Γ((Weights.jet k).weightedSheaf (copies L r) r m,A)) :
    F.polynomial k r m i a s =
      (Z.ambient k r m).act i j a b (F.polynomial k r m j b s) := by
  have e := (Weights.jet k).chart_change m (Copies.frame r (F.trivial j))
    (Copies.frame r (F.trivial i)) b a s
  rw [Copies.matrix r (F.trivial j) a b _ (F.trivial i) (F.factor i j a b)] at e
  refine e.trans (Subtype.ext ?_)
  rw [Weights.pull_val,Copies.scalar_substitution]
  rfl

def localIso :
    Γ((Weights.jet k).weightedSheaf (copies L r) r m,A) ≃ₗ[Γ(X,A)]
      Γ((Z.ambient k r m).sheaf,A) :=
  (F.polynomial k r m i a).trans ((Z.ambient k r m).realize i a)

theorem independent : F.localIso k r m i a = F.localIso k r m j b := by
  apply LinearEquiv.ext
  intro s
  simp only [localIso,LinearEquiv.trans_apply]
  rw [F.change k r m i j a b,WeightCocycle.realize_change]

theorem natural (h : B ≤ A) (s : Γ((Weights.jet k).weightedSheaf (copies L r) r m,A)) :
    F.localIso k r m i (h.trans a) (((Weights.jet k).weightedSheaf (copies L r) r m).res h s) =
      (Z.ambient k r m).sheaf.res h (F.localIso k r m i a s) := by
  simp only [localIso,polynomial,LinearEquiv.trans_apply,WeightCocycle.realize_res]
  exact congrArg ((Z.ambient k r m).realize i (h.trans a))
    ((Weights.jet k).chart_res m (Copies.frame r (F.trivial i)) a h s)

def compareOnBasis :
    BasisComparison ((Weights.jet k).weightedSheaf (copies L r) r m) (Z.ambient k r m).sheaf where
  good := WeightCocycle.Good U
  down a e := a.down e
  cover x := by
    obtain ⟨i,h⟩ := U.covers x
    exact ⟨_,h,i,le_rfl⟩
  linear A h := F.localIso k r m h.choose h.choose_spec
  comm h e s := by
    rw [F.independent k r m _ h.choose _ (e.trans h.choose_spec)]
    exact F.natural k r m _ _ e s

def compare :
    (Weights.jet k).weightedSheaf (copies L r) r m ≅ (Z.ambient k r m).sheaf :=
  (F.compareOnBasis k r m).iso

theorem compare_on (s : Γ((Weights.jet k).weightedSheaf (copies L r) r m,A)) :
    (F.compare k r m).hom.app A s = F.localIso k r m i a s :=
  ((F.compareOnBasis k r m).iso_on ⟨i,a⟩ s).trans
    (DFunLike.congr_fun (F.independent k r m _ i _ a) s)

end Presents
end ScalarChanges
end
end RationalCurves
