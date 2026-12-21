import FanoThreefolds.NativeGenusNineExistenceAssembly
import FanoThreefolds.NativeGenusNineConstructionProof

universe u
namespace FanoThreefolds.PanelE.GenusNine.Existence

/-- A nonempty coefficient open of smooth three-dimensional linear sections of the
primitive Plücker Lagrangian Grassmannian, with an original-field point and the
full polarized conclusion on every specified geometric field fibre. -/
theorem genusNineExistenceStatement_proved : GenusNineExistenceStatement.{u} :=
  genusNineExistence_of_construction genusNineConstructionStatement_proved.{u}

end FanoThreefolds.PanelE.GenusNine.Existence
