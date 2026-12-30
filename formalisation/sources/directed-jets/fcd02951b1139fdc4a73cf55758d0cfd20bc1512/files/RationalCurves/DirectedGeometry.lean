import RationalCurves.JetWeightDeterminant
import RationalCurves.DeterminantFactor

/-! The weight sheaf of the actual relative directed jets. It is
constructed also on every base mapping into the regular locus. -/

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

def atlas (hc : CharZero K ∨ IsIso i) (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r) :
    Charts Y (d.Param n r k) where
  domain P := l ⁻¹ᵁ P.patch.c.base
  covers y := by
    obtain ⟨p,hp⟩ := d.cover n (hl y)
    obtain ⟨f,hf⟩ := p.universal_exists hc hp k
    exact ⟨⟨p,⟨l y,hp⟩,f,hf⟩,hp⟩

variable (m : ℕ)

def cocycle : WeightCocycle (d.atlas n r k l hc hl) (Weights.jet k) (r+1) m where
  act P Q _ a b := P.onWeight Q l a b m
  ident P _ a p := by
    apply Subtype.ext
    rw [Param.onWeight_apply,Param.change_id]
    rfl
  mul P Q T _ a b t p := by
    apply Subtype.ext
    rw [Param.onWeight_apply,Param.onWeight_apply,Param.onWeight_apply,
      ← AlgHom.comp_apply,Param.change_comp]
  restrict P Q _ _ a b h p :=
    Subtype.ext (P.change_res Q l a b h p.val)

def directed := (d.cocycle n hc r k l hl m).sheaf

theorem directed_rank : BundleRank (d.directed n hc r k l hl m)
    ((Weights.jet k).count (r+1) m) := (d.cocycle n hc r k l hl m).rank

def direction (P : d.Param n r k) :
    BundleFrame ((Scheme.Modules.pullback (l ≫ seed d.equations)).obj (upstairs d.equations i))
      (l ⁻¹ᵁ P.patch.c.base) (Fin (r+1)) :=
  P.patch.c.seedFrame l

def directed_det :
    moduleExteriorPower Y (d.directed n hc r k l hl m) ((Weights.jet k).count (r+1) m) ≅
      moduleNegativePower (moduleExteriorPower Y
        ((Scheme.Modules.pullback (l ≫ seed d.equations)).obj (upstairs d.equations i)) (r+1))
          ((Weights.jet k).exponent (r+1) m) :=
  (d.cocycle n hc r k l hl m).determinant (d.direction n r k l) _
    (fun P Q _ a b => P.factor_det Q l a b m hc)

end Data
end Cone
end
end RationalCurves
