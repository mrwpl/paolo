module
public import FanoThreefolds.APIGenusEightConstructionUnit33
public import FanoThreefolds.APIGenusEightConstructionUnit34
public import FanoThreefolds.APIGenusEightConstructionUnit35

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
@[expose] public section
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
variable {k : Type u} [Field k] {G : (Plane k).IdealSheafData} {Y : Scheme.{u}} {j : Y ⟶ Plane k} {n : ℕ}
noncomputable abbrev hasForms {Z : Scheme.{u}} (a : Z ⟶ Plane k) (d : ℕ) :=
  Nonempty (forms (a ≫ projToSpecCoeff k 14) d ≅ pol a (2-(d:ℤ)))

theorem LinearFlag.integral_forms (flag : LinearFlag G rowIdeal j n) (ig : IsIntegral G.subscheme)
    (sm : SmoothOfRelativeDimension 8 (G.subschemeι ≫ projToSpecCoeff k 14)) (up : hasForms G.subschemeι 8)
    (hn : n+1 ≤ 8) (hne : Nonempty Y) : IsIntegral Y ∧ hasForms j (8-n) := by
  apply flag.ascend sm 1 (fun {Z} a d => IsIntegral Z ∧ hasForms a d) ⟨ig,up⟩ _ hn hne
  intro Z a ha hz l hcut d hd hp hc old
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  letI := old.1
  let D := stepIdeal a l
  have hi := step_integral a l (m+1) (by omega)
  have reg := stepSection_regular a l (step_dimension_ne a l (m+1))
  obtain ⟨e⟩ := step_forms a (a ≫ projToSpecCoeff k 14) (stepSection a l) reg D (stepSection_cut a l) m _ old.2.some
  refine ⟨hi,?_⟩
  unfold hasForms
  rw [Category.assoc,show (2 : ℤ) - (↑(m+1) : ℤ) = 2 - (↑(m+2) : ℤ) + 1 by omega]
  exact ⟨e⟩

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
end
