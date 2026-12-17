import FanoThreefolds.NativeGenusTenExistenceAssembly
import FanoThreefolds.NativeGenusTenConstructionProof

universe u
namespace FanoThreefolds.PanelE.GenusTen.Existence

/-- A coefficient open of smooth polarized genus-ten sections of the split
adjoint fivefold, with a point over the original field and the full geometric
conclusion for every specified extension field. -/
theorem genusTenExistenceStatement_proved : GenusTenExistenceStatement.{u} :=
  genusTenExistence_of_construction genusTenConstructionStatement_proved.{u}

end FanoThreefolds.PanelE.GenusTen.Existence
