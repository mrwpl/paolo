import FanoThreefolds.PanelETarget

universe u

namespace FanoThreefolds.PanelE

/-- Both conclusions for every smooth prime Fano threefold under the original numerical
rank and integral Picard-index hypotheses. The degree-two map is onto the scheme-theoretic
image of the complete system. -/
def GeneralAnticanonicalStatement : Prop :=
  AnticanonicalGlobalGenerationStatement.{u} ∧ AnticanonicalMapStatement.{u}

namespace Audit

/-- The two independently expanded statements use stalk germs, numerical one-cycles,
polynomial Proj, and the field degree of the finite map to the kernel subscheme. -/
def ExpandedGeneralAnticanonical : Prop :=
  ExpandedGeneration.{u} ∧ ExpandedMap.{u}

example : GeneralAnticanonicalStatement.{u} = ExpandedGeneralAnticanonical.{u} := rfl

end Audit
end FanoThreefolds.PanelE
