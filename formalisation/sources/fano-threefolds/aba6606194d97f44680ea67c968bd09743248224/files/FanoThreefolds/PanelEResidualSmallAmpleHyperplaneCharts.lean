import FanoThreefolds.PanelEResidualSmallAmpleHyperplane
import FanoThreefolds.PanelECenteredImageCoordinates
import FanoThreefolds.PanelEPointProjAtlasRestrictionDual
import FanoThreefolds.PanelEPointProjAtlasTransitions
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading X_mem_one)
open Stacks.ProjectiveChart (subschemeChart)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf evalAt evalAt_map evalAt_smul_right)

namespace FanoThreefolds.PanelE

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n : ℕ} {X : Scheme.{u}}
variable (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n))

def smallAmplePivotSection (a : Fin (n+1)) : Γ(smallAmpleHyperplane j,⊤) :=
  pullbackGlobalSections j (twistingSheaf (polyGrading k n) 1)
    (degreeSection (polyGrading k n) 1 ⟨MvPolynomial.X a, X_mem_one k n a⟩)

/-- The preimage of a standard polynomial Proj chart is precisely the open on which
the corresponding coordinate trivializes the actual restricted hyperplane line. -/
theorem smallAmplePivot_open (a : Fin (n+1)) : subschemeChart j a =
    Stacks.NonvanishingOpen.nonvanishingOpen X (smallAmpleHyperplane j) (smallAmplePivotSection j a) := by
  let c : polyGrading k n 1 := ⟨MvPolynomial.X a,X_mem_one k n a⟩
  let L := twistingSheaf (polyGrading k n) 1
  let t := degreeSection (polyGrading k n) 1 c
  have ambient := Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
    (polyGrading k n) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n+1)) k)
    (d := 1) Nat.one_pos 1 c
  have pulled := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections j L t
  ext x
  exact ⟨fun hx => pulled.le (ambient.ge hx), fun hx => ambient.le (pulled.ge hx)⟩

def smallAmplePivotFrame (a : Fin (n+1)) (W : X.Opens) (inside : W ≤ subschemeChart j a) :
    Γ(X,W) ≃ₗ[Γ(X,W)] Γ(smallAmpleHyperplane j,W) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X,W) Γ(smallAmpleHyperplane j,W)
      ((smallAmpleHyperplane j).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (smallAmplePivotSection j a)))
    (Stacks.NonvanishingSpelling.bijective_smul X (smallAmpleHyperplane j) (smallAmplePivotSection j a)
      (inside.trans (smallAmplePivot_open j a).le))

@[simp] theorem smallAmplePivotFrame_apply (a : Fin (n+1)) (W : X.Opens)
    (inside : W ≤ subschemeChart j a) (r : Γ(X,W)) :
    smallAmplePivotFrame j a W inside r = r •
      (smallAmpleHyperplane j).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (smallAmplePivotSection j a) := rfl

/-- The coordinate of a section of the dual hyperplane line is evaluation at the
original pivot section, also on affine opens in the intersection of two charts. -/
def smallAmpleHyperplaneDualFrame (a : Fin (n+1)) (W : X.Opens) (aff : IsAffineOpen W)
    (inside : W ≤ subschemeChart j a) : Γ(dualSheaf (smallAmpleHyperplane j),W) ≃ₗ[Γ(X,W)] Γ(X,W) := by
  letI : (smallAmpleHyperplane j).IsQuasicoherent :=
    Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule _
  exact (PointProjAtlas.affineDualByEvaluation (smallAmpleHyperplane j) W aff).trans
    (((smallAmplePivotFrame j a W inside).symm.arrowCongr (LinearEquiv.refl Γ(X,W) Γ(X,W))).trans
      (LinearMap.ringLmapEquivSelf Γ(X,W) Γ(X,W) Γ(X,W)))

theorem smallAmpleHyperplaneDualFrame_apply (a : Fin (n+1)) (W : X.Opens) (aff : IsAffineOpen W)
    (inside : W ≤ subschemeChart j a) (v : Γ(dualSheaf (smallAmpleHyperplane j),W)) :
    smallAmpleHyperplaneDualFrame j a W aff inside v = evalAt (smallAmpleHyperplane j) v
      ((smallAmpleHyperplane j).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (smallAmplePivotSection j a)) := by
  change evalAt (smallAmpleHyperplane j) v (smallAmplePivotFrame j a W inside 1) = _
  rw [smallAmplePivotFrame_apply,one_smul]

private theorem smallAmplePivot_restrict {V W : X.Opens} (h : W ≤ V) (a : Fin (n+1)) :
    (smallAmpleHyperplane j).presheaf.map (homOfLE h).op
      ((smallAmpleHyperplane j).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (smallAmplePivotSection j a)) =
    (smallAmpleHyperplane j).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (smallAmplePivotSection j a) :=
  ((smallAmpleHyperplane j).val.map_comp_apply (homOfLE (le_top : V ≤ ⊤)).op
    (homOfLE h).op (smallAmplePivotSection j a)).symm

/-- On the actual chart overlap the transition for the dual sheaf is the regular
function `X_a / X_b`. It is exactly the ratio preserved by `chartCoeffMap_ratio`. -/
theorem smallAmpleHyperplaneDualFrame_transition (a b : Fin (n+1))
    (W : X.Opens) (aff : IsAffineOpen W) (ha : W ≤ subschemeChart j a) (hb : W ≤ subschemeChart j b)
    (affB : IsAffineOpen (subschemeChart j b)) (v : Γ(dualSheaf (smallAmpleHyperplane j),subschemeChart j b)) :
    smallAmpleHyperplaneDualFrame j a W aff ha ((dualSheaf (smallAmpleHyperplane j)).presheaf.map (homOfLE hb).op v) =
      X.presheaf.map (homOfLE hb).op (PointProjAtlas.coordRatio j b a) *
        X.presheaf.map (homOfLE hb).op (smallAmpleHyperplaneDualFrame j b _ affB le_rfl v) := by
  let H := smallAmpleHyperplane j
  let U := subschemeChart j b
  have lin : H.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (smallAmplePivotSection j a) =
      PointProjAtlas.coordRatio j b a • H.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (smallAmplePivotSection j b) :=
    imageLinearForm_on_standardChart j b ⟨MvPolynomial.X a, X_mem_one k n a⟩
  rw [smallAmpleHyperplaneDualFrame_apply, smallAmpleHyperplaneDualFrame_apply,
    ← smallAmplePivot_restrict j hb a, evalAt_map, lin, evalAt_smul_right]
  exact map_mul (X.presheaf.map (homOfLE hb).op).hom _ _

end FanoThreefolds.PanelE
