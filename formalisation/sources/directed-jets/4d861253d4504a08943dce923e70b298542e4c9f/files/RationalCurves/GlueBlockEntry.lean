import RationalCurves.LocalTensorEntry

/-! Glue over all frames of the original line, so the restriction
formula can subsequently be used on any affine open of the base. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3700

open TopologicalSpace Opposite
namespace Block
variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] {k r : ℕ}
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U)
  (q : Fin k) (I : Fin (size q) → Fin r)
variable {Z : Scheme.{u}} (j : Z ⟶ (space L k r).left) {D E : Z.Opens}
    (l : D ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ A)

theorem glue :
    ∃ t : Γ(line q j,⊤), ∀ (W : C.Opens) (s : Γ(L,W)) (f : IsFrame L W s),
      (line q j).res (le_top : (j ≫ (space L k r).hom) ⁻¹ᵁ W ≤ ⊤) t =
        piece f le_rfl q I j le_rfl := by
  let g := j ≫ (space L k r).hom
  let T := Σ W : C.Opens, { s : Γ(L,W) // IsFrame L W s }
  let B : T → Z.Opens := fun u => g ⁻¹ᵁ u.1
  let v : ∀ u, Γ(line q j,B u) := fun u => piece u.2.property le_rfl q I j le_rfl
  have cover : (⊤ : Z.Opens) ≤ iSup B := by
    intro z _
    obtain ⟨W,hz,s,hs⟩ := exists_frame L (g z)
    exact Opens.mem_iSup.mpr ⟨⟨W,s,hs⟩,hz⟩
  have comp : TopCat.Presheaf.IsCompatible (line q j).presheaf B v := by
    intro u w
    have b : B u ⊓ B w ≤ g ⁻¹ᵁ (u.1 ⊓ w.1) := fun _ hz => hz
    exact (piece_res u.2.property le_rfl q I j le_rfl inf_le_left inf_le_left b).trans
      ((piece_change u.2.property inf_le_left q I j b w.2.property inf_le_right).trans
        (piece_res w.2.property le_rfl q I j le_rfl inf_le_right inf_le_right b).symm)
  let Q : TopCat.Sheaf Ab Z := ⟨_,(line q j).isSheaf⟩
  obtain ⟨t,ht,-⟩ := Q.existsUnique_gluing' B ⊤ (fun _ => homOfLE le_top) cover v comp
  exact ⟨t,fun W s f => ht ⟨W,s,f⟩⟩

def component : Γ(line q j,⊤) := (glue q I j).choose

theorem component_on :
    (line q j).res (le_top : D ≤ ⊤) (component q I j) =
      piece h a q I j l := by
  have d : D ≤ (j ≫ (space L k r).hom) ⁻¹ᵁ U := fun _ ht => a (l ht)
  rw [← res_res (line q j) d le_top,component,(glue q I j).choose_spec U x h]
  exact piece_res h le_rfl q I j le_rfl a d l

end Block
end
end RationalCurves.Ambient
