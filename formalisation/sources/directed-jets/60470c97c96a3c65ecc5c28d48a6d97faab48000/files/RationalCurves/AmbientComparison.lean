import RationalCurves.AmbientFrame
import RationalCurves.RestrictToJets

/-! The surjection from the intrinsic weighted tensor sheaf and
the local formula for its kernel. -/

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
  [V.IsCoherent] [Mono i] (d : Data i)

open Jets

namespace Data
variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (r k : ℕ) [NeZero k] {Y : Scheme.{u}} (l : Y ⟶ X)
    (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r)

variable (m : ℕ)

def presentation : (d.ratios n hc r k l hl).Presents ((Scheme.Modules.pullback l).obj (M d.e)) where
  sectionOf P := P.generator l
  trivial P := P.frame l
  factor P Q _ a b := P.generator_change Q l a b

abbrev ambientBundle := copies ((Scheme.Modules.pullback l).obj (M d.e)) (d.N+1)

def presentAmbient : (Weights.jet k).weightedSheaf (d.ambientBundle l) (d.N+1) m ≅
    d.ambientSections n hc r k l hl m :=
  (d.presentation n hc r k l hl).compare k (d.N+1) m

def fromAmbient : (Weights.jet k).weightedSheaf (d.ambientBundle l) (d.N+1) m ⟶
    d.directed n hc r k l hl m :=
  (d.presentAmbient n hc r k l hl m).hom ≫ d.restrictJets n hc r k l hl m

theorem fromAmbient_epi : Epi (d.fromAmbient n hc r k l hl m) := by
  have := d.restrictJets_epi n hc r k l hl m
  unfold fromAmbient
  infer_instance

variable (P : d.Param n r k) {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base)

theorem kernel_on (s : Γ((Weights.jet k).weightedSheaf (d.ambientBundle l) (d.N+1) m,A)) :
    (d.fromAmbient n hc r k l hl m).app A s = 0 ↔
      ((Weights.jet k).chart m (Copies.frame (d.N+1) (P.frame l)) a s).val ∈
        (P.patch.family.base (P.coeffs l a)).ideal k := by
  have e := (d.presentation n hc r k l hl).compare_on k (d.N+1) m P a s
  have e' := congrArg (fun w => (d.restrictJets n hc r k l hl m).app A w = 0) e
  exact (iff_of_eq e').trans (d.restrict_zero n hc r k l hl m P a
    ((Weights.jet k).chart m (Copies.frame (d.N+1) (P.frame l)) a s))

end Data
end Cone
end
end RationalCurves
