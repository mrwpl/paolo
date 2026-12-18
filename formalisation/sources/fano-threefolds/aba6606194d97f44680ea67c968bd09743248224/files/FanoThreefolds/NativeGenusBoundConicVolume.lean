import FanoThreefolds.NativeGenusBoundAmpleVolume
import FanoThreefolds.NativeGenusBoundPointConic

/-! Original-field conics outside the residual volumes of the ample alternative. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance conicVolumeTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}

def HasPointConic (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) : Prop :=
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧
    ThroughConic s (sheafDual (canonicalBundle s)) p

set_option maxHeartbeats 650000 in
/-- An intrinsic threefold of genus at least ten has a rational point on an
integral degree-two curve, or belongs to the remaining seven volumes. -/
theorem conic_or_residual_volumes (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d) (lo : 18 ≤ d) :
    HasPointConic s dy ∨ d = 28 ∨ d = 30 ∨ d = 32 ∨ d = 34 ∨ d = 36 ∨ d = 64 ∨ d = 66 := by
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let n := Module.finrank k (globalSectionsOverField k s H) - 7
  have rank : 2 * (Module.finrank k (globalSectionsOverField k s H) : ℤ) = d + 6 :=
    (sectionRanks s dy v).1
  have large : 5 ≤ n := by unfold n; omega
  have value : d = 2 * (n : ℤ) + 8 := by unfold n; omega
  have vol : AtVolume s dy (2 * (n : ℤ) + 8) := value ▸ v
  obtain ⟨p,hp,cl,nz,proj,sm,dx,⟨e⟩,_,_,m,j,proper,_,_,_,_,_,_,_,_,_,_,_,alt⟩ :=
    exists_point_conic_alternative s dy vol large
  letI := cl
  letI := proj
  letI := sm
  rcases alt with ⟨_,amp⟩ | ⟨_,curve⟩
  · exact Or.inr (ample_volume s dy v p hp nz dx amp e lo)
  · exact Or.inl ⟨p,hp,cl,curve⟩

/-- This includes the forbidden genus eleven and every genus at least 35. -/
theorem conic_of_volume (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (range : 18 ≤ d ∧ (d ≤ 26 ∨ (38 ≤ d ∧ d ≤ 62) ∨ 68 ≤ d)) : HasPointConic s dy := by
  rcases conic_or_residual_volumes s dy v range.1 with conic | values
  · exact conic
  · omega

end FanoThreefolds.PanelE.GenusBound.Point
