import FanoThreefolds.NativeGenusNineConstructionCellPolynomials

open MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusNine.LinearAmbient

variable {k : Type u} [Field k]
abbrev Vars := ULift.{u} (Fin 6)

/-- Substitution from a primitive projective pivot chart to a symmetric six-entry graph. -/
noncomputable def exchange (m : Fin 3 → Bool) :
    MvPolynomial (Fin 13) k →ₐ[k] MvPolynomial Vars.{u} k :=
  (renameEquiv k Equiv.ulift.symm).toAlgHom.comp (Transversal.substitutionAlg k m)

theorem exchange_surj (m : Fin 3 → Bool) : Function.Surjective (exchange (k := k) m) :=
  (renameEquiv k Equiv.ulift.symm).surjective.comp (Transversal.substitution_surjective k m)

end FanoThreefolds.PanelE.GenusNine.LinearAmbient
