import RationalCurves.AmbientBlocks
import RationalCurves.DirectedGeometry
import RationalCurves.CocycleEpimorphism

/-! Restrict the ambient polynomials by evaluation on the universal
arc over each trivializing open. -/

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

def ratios : ScalarChanges (d.atlas n r k l hc hl) where
  factor P Q _ a b := P.scale Q l a b
  ident P _ a := P.patch.factor_id l a
  mul P Q T _ a b t := P.patch.factor_mul Q.patch l a b T.patch t
  compat P Q _ _ a b h := P.patch.factor_res Q.patch l a b h

def ambientSystem := (d.ratios n hc r k l hl).ambient k (d.N+1) m

def ambientSections := (d.ambientSystem n hc r k l hl m).sheaf

def quotientArrow : WeightCocycle.Arrow (d.ambientSystem n hc r k l hl m)
    (d.cocycle n hc r k l hl m) where
  linear P _ a := Jets.restriction (induced_graded P.graded (P.coeffs l a)) m
  change P Q _ a b p := Subtype.ext (((P.change_spec Q l a b).compat p.val).symm)
  res P A B a h p := by
    apply Subtype.ext
    change tupleMap (induced P.tuple (P.coeffs l (h.trans a)))
      (MvPolynomial.map (RationalCurves.restriction h) p.val) =
        MvPolynomial.map (RationalCurves.restriction h)
          (tupleMap (induced P.tuple (P.coeffs l a)) p.val)
    rw [induced_natural,Param.coeffs_res]

def restrictJets : d.ambientSections n hc r k l hl m ⟶ d.directed n hc r k l hl m :=
  (d.quotientArrow n hc r k l hl m).hom

theorem restrictJets_epi : Epi (d.restrictJets n hc r k l hl m) :=
  (d.quotientArrow n hc r k l hl m).epi (fun P _ a =>
    ((P.patch.is_chart P.universal).base (P.coeffs l a)).onto
      (induced_graded P.graded (P.coeffs l a)) m)

end Data
end Cone
end
end RationalCurves
