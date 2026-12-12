import FanoThreefolds.NativeGenusSevenExistenceAssembly
import FanoThreefolds.NativeGenusSevenConstructionAssembly

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence

/-- A nonempty coefficient open of smooth three-dimensional linear sections of the
Cartan spinor tenfold in half-spin projective space, with an original-field point and the
full polarized conclusion on every specified geometric field fibre. -/
theorem genusSevenExistenceStatement_proved : GenusSevenExistenceStatement.{u} :=
  genusSevenExistence_of_construction genusSevenConstructionStatement_proved.{u}

end FanoThreefolds.PanelE.GenusSeven.Existence
