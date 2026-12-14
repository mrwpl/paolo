import FanoThreefolds.NativeGenusSevenConstructionAmbientModel
import FanoThreefolds.NativeGenusSevenConstructionSmoothFlag

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelE.API20261208.GenusEight

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor

private theorem full_zero_rows {k σ : Type u} [Field k] [Finite σ]
    (f : Fin 0 → MvPolynomial σ k) : Jets.Full f := by
  intro x _
  have minor (M : Matrix (Fin 0) (Fin 0) k) : M.det ≠ 0 :=
    fun hz => one_ne_zero ((Matrix.det_fin_zero (A := M)).symm.trans hz)
  exact ⟨Function.Embedding.ofIsEmpty, minor _⟩

theorem ambient_smooth_dimension (k : Type u) [Field k] [IsAlgClosed k] :
    SmoothOfRelativeDimension 10 (ambientBase k) := by
  let L : Fin 0 → Flag.Lin k := Fin.elim0
  have ideal : (embedding k).ker = Flag.cut L := by
    change (spinorIdeal k).subschemeι.ker = Flag.cut L
    rw [Scheme.IdealSheafData.ker_subschemeι]
    simp only [Flag.cut, iSup_of_empty, sup_bot_eq]
  have regular : Flag.regularRows L := fun j => full_zero_rows (Flag.evaluateRow j ∘ L)
  exact Flag.smooth_of_regularRows L (embedding k) ideal regular

end FanoThreefolds.PanelE.GenusSeven.Spinor
