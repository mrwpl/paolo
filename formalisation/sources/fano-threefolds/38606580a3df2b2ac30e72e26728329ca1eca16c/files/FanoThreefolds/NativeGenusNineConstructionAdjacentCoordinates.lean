import FanoThreefolds.NativeGenusNineConstructionCellPolynomials
import FanoThreefolds.NativeGenusNineConstructionAdjacentVolume
import FanoThreefolds.NativeGenusNineConstructionDisplayedMinors
import FanoThreefolds.PanelEPointProjAtlasTransitions

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart FanoThreefolds.PanelE.PointProjAtlas
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusNine.Adjacent
open Transversal

section Coordinates
variable {R : Type u} [CommRing R]

def coordinates (b : Bool) (p : Fin 14 → R) : Fin 6 → R :=
  if b then ![-p 0,p 2,p 3,p 12,-p 11,p 10] else ![p 1,p 2,p 3,p 4,p 5,p 6]

private theorem read_graph (b : Bool) (v : Fin 6 → R) : coordinates b (graphValues (mask b) v) = v := by
  cases b
  · rw [bigCell_coordinates]
    funext i
    fin_cases i <;> rfl
  · exact adjacent_readback v

private theorem left_cofactors (v : Fin 6 → R) :
    let p := graphValues (mask false) v
    p 0 = 1 ∧ p 12 = v 0*v 3-v 1^2 ∧ p 11 = v 1*v 2-v 0*v 4 ∧ p 10 = v 0*v 5-v 2^2 := by
  dsimp only
  rw [bigCell_coordinates]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem exchange_of_ratios (v : Fin 6 → R) (q : Fin 14 → R) (z : R)
    (hz : z * v 0 = 1) (hq : ∀ i, q i = z * graphValues (mask false) v i) :
    coordinates true q = exchange v z := by
  let p := graphValues (mask false) v
  obtain ⟨p0, p12, p11, p10⟩ := left_cofactors v
  have p2 : p 2 = v 1 := congrFun (read_graph false v) 1
  have p3 : p 3 = v 2 := congrFun (read_graph false v) 2
  change ∀ i, q i = z * p i at hq
  change p 0 = 1 at p0
  change p 12 = _ at p12
  change p 11 = _ at p11
  change p 10 = _ at p10
  funext i
  fin_cases i <;> simp [coordinates, exchange, hq, p0, p2, p3, p12, p11, p10] <;>
    first | linear_combination v 3 * hz | linear_combination v 4 * hz | linear_combination v 5 * hz
end Coordinates

variable (k : Type u) [Field k]
noncomputable abbrev embedding := (lagrangianIdeal k).subschemeι
noncomputable abbrev overlap := intersectChart (embedding k) 0 1
noncomputable abbrev left := leftRes (embedding k) 0 1
noncomputable abbrev right := rightRes (embedding k) 0 1
noncomputable abbrev zRatio := right k (coordRatio (embedding k) 1 0)

noncomputable def localCoordinates (m : Fin 3 → Bool) (i : Fin 6) :
    Γ((lagrangianIdeal k).subscheme,openChart k m) := (cellRing k m).symm (X i)

private theorem actual_graph (m : Fin 3 → Bool) :
    coordRatio (embedding k) (chartIndex m) = graphValues m (localCoordinates k m) := by
  have h := graphValues_map m (cellRing k m).symm.toRingHom (MvPolynomial.X (R := k) : Fin 6 → _)
  funext i
  calc
    _ = (cellRing k m).symm (graphValues m (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) k) i) :=
      (cellRing k m).eq_symm_apply.mpr (substitution_dehom_X k m i)
    _ = _ := congrFun h i

noncomputable abbrev xOverlap (i : Fin 6) := left k (localCoordinates k (mask false) i)

private theorem left_values :
    (fun i => left k (coordRatio (embedding k) 0 i)) = graphValues (mask false) (xOverlap k) := by
  change (left k) ∘ coordRatio (embedding k) (chartIndex (mask false)) = _
  rw [actual_graph]
  exact graphValues_map _ _ _

theorem zRatio_inverse : zRatio k * xOverlap k 0 = 1 := by
  have h := ratio_transition (embedding k) 0 1 0
  have h1 : left k (coordRatio (embedding k) 0 1) = xOverlap k 0 :=
    (congrFun (left_values k) 1).trans (congrFun (read_graph false (xOverlap k)) 0)
  rw [h1, congrFun (left_values k) 0, (left_cofactors (xOverlap k)).1] at h
  exact h

/-- The transition holds in the structure sheaf of the actual chart overlap. -/
theorem coordinate_change :
    (fun i => right k (localCoordinates k (mask true) i)) = exchange (xOverlap k) (zRatio k) := by
  let q (i : Fin 14) := right k (coordRatio (embedding k) 1 i)
  have hq : q = graphValues (mask true) (fun i => right k (localCoordinates k (mask true) i)) := by
    change (right k) ∘ coordRatio (embedding k) (chartIndex (mask true)) = _
    rw [actual_graph]
    exact graphValues_map _ _ _
  rw [← read_graph true (fun i => right k (localCoordinates k (mask true) i)), ← hq]
  apply exchange_of_ratios _ _ _ (zRatio_inverse k)
  intro i
  have h := ratio_transition (embedding k) 0 1 i
  rw [congrFun (left_values k) 1, congrFun (left_values k) i] at h
  change q i * _ = _ at h
  have first : graphValues (mask false) (xOverlap k) 1 = xOverlap k 0 :=
    congrFun (read_graph false (xOverlap k)) 0
  rw [first] at h
  linear_combination zRatio k * h - q i * zRatio_inverse k

end FanoThreefolds.PanelE.GenusNine.Adjacent
