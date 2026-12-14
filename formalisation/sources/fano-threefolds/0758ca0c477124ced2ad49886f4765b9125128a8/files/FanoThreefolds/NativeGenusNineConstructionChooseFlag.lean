import FanoThreefolds.NativeGenusNineConstructionSmoothFlags
import FanoThreefolds.APIGenusEightConstructionUnit31

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (shorter)
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame
universe u
namespace FanoThreefolds.PanelE.GenusNine.LinearAmbient

variable {k : Type u} [Field k]
noncomputable abbrev restrictedEquation (l : Lin k) := (rowIdeal l).comap (inclusion k)
noncomputable abbrev cutFamily {n : ℕ} (L : Fin n → Lin k) :=
  lagrangianIdeal k ⊔ ⨆ i, restrictedEquation (L i)

theorem cutFamily_shorten {n : ℕ} (L : Fin (n+1) → Lin k) (c : Fin n → k) :
    cutFamily L = cutFamily (shorter L c) ⊔ restrictedEquation (L 0) := by
  have eqn := sumIdeal_shorten (k := k) rowIdeal (fun t l => form_lin_cell t l) L c
  have restricted := congrArg (fun I => Scheme.IdealSheafData.comap I (inclusion k)) eqn
  simp only [Scheme.IdealSheafData.comap_sup, (Scheme.IdealSheafData.map_gc (inclusion k)).l_iSup]
    at restricted
  simpa only [cutFamily, restrictedEquation, sup_assoc] using congrArg (lagrangianIdeal k ⊔ ·) restricted

/-- A single row shortening takes place over the original field. Its Cartier
step in the larger projective space has exactly the required ideal on the
original polynomial model. -/
theorem choose_smooth_flag
    (good : ∀ {n : ℕ}, (Fin n → Lin k) → Prop)
    (shorten : ∀ {n : ℕ} (L : Fin (n+1) → Lin k), good L → ∃ c : Fin n → k, good (shorter L c))
    (test : ∀ {n : ℕ} (L : Fin n → Lin k), good L →
      ∀ {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j],
        j.ker = cutFamily L → SmoothOfRelativeDimension (6 - n) (j ≫ projToSpecCoeff k 13))
    {n : ℕ} (L : Fin n → Lin k) (h : good L) (hn : n ≤ 6) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)),
      IsClosedImmersion j ∧ j.ker = cutFamily L ∧
      SmoothFlag ((lagrangianIdeal k).subschemeι ≫ inclusion k) 6 (j ≫ inclusion k) (6-n) := by
  induction n with
  | zero =>
    exact ⟨_, _, inferInstance,
      by simp only [cutFamily, iSup_of_empty, sup_bot_eq, Scheme.IdealSheafData.ker_subschemeι], .base⟩
  | succ n ih =>
    obtain ⟨c, ok⟩ := shorten L h
    obtain ⟨P, j, cj, hj, prev⟩ := ih (shorter L c) ok (by omega)
    letI := cj
    let D := stepIdeal (j ≫ inclusion k) (L 0)
    let i := D.subschemeι ≫ j
    letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ j))
    have D_eq : D = (restrictedEquation (L 0)).comap j :=
      Scheme.IdealSheafData.comap_comp _ _ _
    have image : i.ker = cutFamily L := by
      rw [cutFamily_shorten L c, ← hj]
      change (D.subschemeι ≫ j).ker = j.ker ⊔ restrictedEquation (L 0)
      rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, D_eq,
        Stacks.IdealSheaf.map_comap_of_isClosedImmersion, sup_comm]
    have sm : SmoothOfRelativeDimension (6-(n+1))
        (D.subschemeι ≫ (j ≫ inclusion k) ≫ projToSpecCoeff k 14) := by
      simpa only [i, Category.assoc, inclusion_over] using test L h i image
    have prev' : SmoothFlag ((lagrangianIdeal k).subschemeι ≫ inclusion k) 6
        (j ≫ inclusion k) ((6-(n+1))+1) := (show 6-n = (6-(n+1))+1 by omega) ▸ prev
    refine ⟨_, i, inferInstance, image, ?_⟩
    change SmoothFlag _ 6 ((D.subschemeι ≫ j) ≫ inclusion k) (6-(n+1))
    rw [Category.assoc]
    exact .cut prev' (L 0) sm

end FanoThreefolds.PanelE.GenusNine.LinearAmbient
