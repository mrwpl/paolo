import FanoThreefolds.CubicDegree
import FanoThreefolds.RecognitionSectionsMember

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite

universe u

namespace FanoThreefolds

@[instance_reducible] noncomputable local instance quadraticCutEulerMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

attribute [local instance] recognitionDivisorInvertible

variable {k : Type u} [Field k]

/-- The regular-section exact sequence computes the Euler characteristic on
its zero scheme. The ambient scheme can itself be singular. -/
theorem quadrics_regularCut_euler {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (t : L.sections) (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.2 t)
    (D : Y.IdealSheafData) (eqD : zeroScheme Y L (t.eval (op ⊤)) = D)
    (A B : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A]
    (e : A ⊗ L ≅ B) [hA : A.IsCoherent] [hB : B.IsCoherent]
    [hDB : ((Scheme.Modules.pullback D.subschemeι).obj B).IsCoherent] :
    eulerCharacteristic k (D.subschemeι ≫ p) ((Scheme.Modules.pullback D.subschemeι).obj B) =
      eulerCharacteristic k p B - eulerCharacteristic k p A := by
  subst D
  let i := (zeroScheme Y L (t.eval (op ⊤))).subschemeι
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian (zeroScheme Y L (t.eval (op ⊤))).subscheme :=
    isLocallyNoetherian_of_isClosedImmersion i
  letI hAL : (A ⊗ L : Y.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_of_iso e.symm hB
  obtain ⟨w, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection Y L t reg A
  let S := ShortComplex.mk _ _ w
  letI : S.X₃.IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules seq hA hAL
  let U := (Scheme.Modules.pullback i).obj (A ⊗ L : Y.Modules)
  letI hu : U.IsCoherent := isCoherent_pullback i _
  letI hpu : ((Scheme.Modules.pushforward i).obj U).IsCoherent := inferInstanceAs S.X₃.IsCoherent
  have add := eulerCharacteristic_add_of_shortExact k p seq
  have ambient := eulerCharacteristic_eq_of_iso k p e
  have restrict := eulerCharacteristic_eq_of_iso k (i ≫ p) ((Scheme.Modules.pullback i).mapIso e)
  have push := eulerCharacteristic_pushforward_of_isClosedImmersion k i p U hu hpu
  change eulerCharacteristic k p (A ⊗ L) =
    eulerCharacteristic k p A + eulerCharacteristic k p ((Scheme.Modules.pushforward i).obj U) at add
  exact eq_sub_iff_add_eq.mpr (by rw [← restrict, ← push, add_comm, ← add, ambient])

end FanoThreefolds
