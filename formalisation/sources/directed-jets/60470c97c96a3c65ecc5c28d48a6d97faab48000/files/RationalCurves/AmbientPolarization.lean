import RationalCurves.AmpleOnPullback
import RationalCurves.AmbientComparison

/-! The ambient space over the test curve and the precise factorial
polarization from v13. No choice of a larger Veronese degree. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

theorem divides (j : Vars.{u} k r) : weights k r j ∣ k.factorial :=
  Nat.dvd_factorial (positive k r j) j.down.1.isLt

def twist (m : ℕ) : (space L k r).left.Modules :=
  Scheme.relativeProj.twist (algebra L k r) m

theorem twist_line_bundle (d : ℕ) (hd : k.factorial ∣ d) (h : 0 < d) :
    (twist L k r d).IsLineBundle :=
  WeightedAtlas.twist_line (atlas L k r) d (fun j => dvd_trans (divides k r j) hd) h

instance factorial_line : (twist L k r k.factorial).IsLineBundle :=
  twist_line_bundle L k r _ dvd_rfl (Nat.factorial_pos k)

theorem twist_ample (V : C.affineOpens) :
    IsAmple ((Scheme.Modules.pullback ((space L k r).hom ⁻¹ᵁ V.1).ι).obj
      (twist L k r k.factorial)) :=
  WeightedAtlas.ample_pull (positive k r) (atlas L k r)
    k.factorial (divides k r) (Nat.factorial_pos k) V

end
end RationalCurves.Ambient

namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X) (k : ℕ)

abbrev curveLine := (Scheme.Modules.pullback f).obj (M d.e)
def projective := Ambient.space (d.curveLine f) k (d.N+1)
def polarization : (d.projective f k).left.Modules :=
  Ambient.twist (d.curveLine f) k (d.N+1) k.factorial

instance polarized : (d.polarization f k).IsLineBundle :=
  Ambient.factorial_line _ _ _

instance proper : IsProper (d.projective f k).hom :=
  Ambient.proper _ _ _

theorem relative_ample (W : C.affineOpens) :
    IsAmple ((Scheme.Modules.pullback ((d.projective f k).hom ⁻¹ᵁ W.1).ι).obj
      (d.polarization f k)) :=
  Ambient.twist_ample _ _ _ W

end
end RationalCurves.Cone.Data
