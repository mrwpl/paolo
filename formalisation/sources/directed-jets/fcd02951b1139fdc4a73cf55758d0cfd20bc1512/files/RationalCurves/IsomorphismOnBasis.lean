import RationalCurves.BasisIso

/-! Test a sheaf homomorphism for invertibility on sections
over an open basis. -/

open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace RationalCurves.BasisIso
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {L N : X.Modules} (φ : L ⟶ N)

theorem local_iso (g : X.Opens → Prop)
    (hc : ∀ {U : X.Opens} {x : X}, x ∈ U → ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧ g V)
    (hb : ∀ A, g A → Function.Bijective (φ.app A).hom) : IsIso φ := by
  let e : BasisIso L N := {
    good := g
    cover := hc
    linear := fun A a => LinearEquiv.ofBijective (φ.val.app (op A)).hom (hb A a)
    comm := fun a b h s => PresheafOfModules.naturality_apply φ.val (homOfLE h).op s }
  have he : φ = e.iso.hom := by
    apply Scheme.Modules.hom_ext
    intro A
    ext s
    apply e.extOn (F := N)
    intro B i b
    exact (PresheafOfModules.naturality_apply φ.val (homOfLE i).op s).symm.trans
      (e.value_res s i b).symm
  rw [he]
  infer_instance

end
end RationalCurves.BasisIso
