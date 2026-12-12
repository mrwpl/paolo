module
public import FanoThreefolds.APIGenusEightConstructionUnit28
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
@[expose] public section
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
variable {k : Type u} [Field k]

/-- A flag in the given projective space. The successor is the actual inverse-image divisor. -/
inductive LinearFlag (G : (Plane k).IdealSheafData) (J : Lin k → (Plane k).IdealSheafData) :
    ∀ {Y : Scheme.{u}}, (Y ⟶ Plane k) → ℕ → Prop where
  | base : LinearFlag G J G.subschemeι 0
  | step {Y : Scheme.{u}} {j : Y ⟶ Plane k} {n : ℕ} (old : LinearFlag G J j n) (l : Lin k)
      (smooth : SmoothOfRelativeDimension (8-(n+1)) (((J l).comap j).subschemeι ≫ j ≫ projToSpecCoeff k 14)) :
      LinearFlag G J (((J l).comap j).subschemeι ≫ j) (n+1)

variable {G : (Plane k).IdealSheafData} {J : Lin k → (Plane k).IdealSheafData} {n : ℕ} {Y : Scheme.{u}} {j : Y ⟶ Plane k}

theorem LinearFlag.closed (flag : LinearFlag G J j n) : IsClosedImmersion j := by
  induction flag with
  | base => infer_instance
  | step _ _ _ ih => infer_instance

theorem LinearFlag.smoothDim (flag : LinearFlag G J j n) (sm : SmoothOfRelativeDimension 8 (G.subschemeι ≫ projToSpecCoeff k 14)) : SmoothOfRelativeDimension (8-n) (j ≫ projToSpecCoeff k 14) := by
  cases flag with
  | base => exact sm
  | step _ _ h => rwa [Category.assoc]

/-- Induct up from the ambient scheme, carrying a point of the last member down to ensure every prefix is nonempty. -/
theorem LinearFlag.ascend (flag : LinearFlag G J j n) (sm : SmoothOfRelativeDimension 8 (G.subschemeι ≫ projToSpecCoeff k 14))
    (floor : ℕ) (P : ∀ {Z : Scheme.{u}}, (Z ⟶ Plane k) → ℕ → Prop) (base : P G.subschemeι 8)
    (step : ∀ {Z : Scheme.{u}} (a : Z ⟶ Plane k) [IsClosedImmersion a] [Nonempty Z] (l : Lin k) [Nonempty ((J l).comap a).subscheme] (d : ℕ), floor ≤ d →
      SmoothOfRelativeDimension (d+1) (a ≫ projToSpecCoeff k 14) → SmoothOfRelativeDimension d (((J l).comap a).subschemeι ≫ a ≫ projToSpecCoeff k 14) →
      P a (d+1) → P (((J l).comap a).subschemeι ≫ a) d) :
    n + floor ≤ 8 → Nonempty Y → P j (8-n) := by
  induction flag with
  | base => exact fun _ _ => base
  | @step Z a r prev l hs ih =>
    intro hr hne
    letI := hne
    letI : Nonempty Z := hne.map ((J l).comap a).subschemeι.base
    letI := prev.closed
    let d := 8-(r+1)
    have hd : 8-r = d+1 := by dsimp [d]; omega
    apply step a l d (by dsimp [d]; omega) (hd ▸ prev.smoothDim sm) hs
    exact hd ▸ ih (by omega) ‹Nonempty Z›

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
end
