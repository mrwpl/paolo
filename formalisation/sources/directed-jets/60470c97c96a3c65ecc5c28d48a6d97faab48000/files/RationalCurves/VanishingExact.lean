import RationalCurves.IntegralSupport
import MiyaokaMori.AlgebraicGeometry.Cohomology.Vanishing.Stacks02uxAux
import MiyaokaMori.AlgebraicGeometry.Cohomology.Basic.SheafCohomologyLinearLongExact
import MiyaokaMori.AlgebraicGeometry.Modules.Tensor.TensorRightInvertibleEquivalence
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.ModulesFiniteTypeInstances
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.Stacks01ce01id
import MiyaokaMori.AlgebraicGeometry.Modules.Stacks0892_TensorPowIsos

/-! The two exact-sequence implications needed to descend vanishing
from the integral components of a support. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X : Scheme.{u}} {G F : X.Modules}

def Acyclic (F : X.Modules) : Prop := Sheaf.HVanishAbove 0 F.toAddCommGrpSheaf

theorem Acyclic.iso (h : Acyclic F) (e : F ≅ G) : Acyclic G :=
  Sheaf.hVanishAbove_of_iso ((SheafOfModules.toSheaf X.ringCatSheaf).mapIso e) 0 h

theorem Acyclic.zero (hF : IsZero F) : Acyclic F :=
  Sheaf.hVanishAbove_of_isZero ((SheafOfModules.toSheaf X.ringCatSheaf).map_isZero hF) 0

theorem Acyclic.exact {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (Acyclic S.X₁ → Acyclic S.X₂ → Acyclic S.X₃) ∧
    (Acyclic S.X₁ → Acyclic S.X₃ → Acyclic S.X₂) :=
  ⟨Sheaf.hVanishAbove_X₃_of_shortExact (shortExact_toAddCommGrpSheaf hS) 0,
   Sheaf.hVanishAbove_X₂_of_shortExact (shortExact_toAddCommGrpSheaf hS) 0⟩

variable (L : X.Modules) [L.IsLineBundle]

theorem coherent_twist (G : X.Modules) [G.IsCoherent] :
    (Scheme.Modules.tensor G L).IsCoherent := by
  have hq : G.IsQuasicoherent := IsCoherent.quasicoherent
  have hf : G.IsFiniteType := IsCoherent.finiteType
  exact ⟨inferInstance, inferInstance⟩

theorem exact_twist {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (Acyclic (Scheme.Modules.tensor S.X₁ L) → Acyclic (Scheme.Modules.tensor S.X₂ L) →
      Acyclic (Scheme.Modules.tensor S.X₃ L)) ∧
    (Acyclic (Scheme.Modules.tensor S.X₁ L) → Acyclic (Scheme.Modules.tensor S.X₃ L) →
      Acyclic (Scheme.Modules.tensor S.X₂ L)) := by
  have : (MonoidalCategory.tensorRight L).IsEquivalence :=
    isEquivalence_tensorRight_of_isLineBundle L
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (MonoidalCategory.tensorRight L) :=
    inferInstance
  have : (MonoidalCategory.tensorRight L).PreservesZeroMorphisms := inferInstance
  have h := Acyclic.exact (hS.map_of_exact (MonoidalCategory.tensorRight L))
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₃ => ?_⟩
  · exact (h.1 (h₁.iso (tensorIsoTensorObj _ _)) (h₂.iso (tensorIsoTensorObj _ _))).iso
      (tensorIsoTensorObj _ _).symm
  · exact (h.2 (h₁.iso (tensorIsoTensorObj _ _)) (h₃.iso (tensorIsoTensorObj _ _))).iso
      (tensorIsoTensorObj _ _).symm

theorem acyclic_zero_twist (hF : IsZero F) :
    Acyclic (Scheme.Modules.tensor F L) := by
  have : (MonoidalCategory.tensorRight L).IsEquivalence :=
    isEquivalence_tensorRight_of_isLineBundle L
  exact (Acyclic.zero ((MonoidalCategory.tensorRight L).map_isZero hF)).iso
    (tensorIsoTensorObj _ _).symm

end
end RationalCurves.Positivity
