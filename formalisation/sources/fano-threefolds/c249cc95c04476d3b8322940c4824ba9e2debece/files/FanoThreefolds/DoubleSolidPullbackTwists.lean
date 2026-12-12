import FanoThreefolds.DoubleSolidProposal
import FanoThreefolds.CubicAdjunction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistTensorIsoTwist)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.doubleSolidTwistInvertible

namespace FanoThreefolds

@[instance_reducible] private noncomputable local instance doubleSolidPullbackMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

noncomputable abbrev doubleSolidPullTwist {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (n : ℤ) := (Scheme.Modules.pullback π).obj (doubleSolidTwist k n)

theorem doubleSolidPullTwist_invertible {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (n : ℤ) :
    Stacks.Ample.IsInvertibleModule X (doubleSolidPullTwist π n) :=
  isInvertible_pullbackObj π (doubleSolidTwist k n)

attribute [local instance] doubleSolidPullTwist_invertible

noncomputable def doubleSolidPullTwistProduct {k : Type u} [Field k] {X : Scheme.{u}}
    (π : X ⟶ DoubleSolidBase k) (a b c : ℤ) (e : a + b = c) :
    doubleSolidPullTwist π a ⊗ doubleSolidPullTwist π b ≅ doubleSolidPullTwist π c :=
  (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso π _ _).symm ≪≫
    (Scheme.Modules.pullback π).mapIso (twistTensorIsoTwist (polyGrading k 3)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) a b c e)

end FanoThreefolds
