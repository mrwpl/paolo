import FanoThreefolds.NativeGenusSevenConstructionFlagDegree
import FanoThreefolds.PanelGRegularCutProof

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Flag
noncomputable section
@[instance_reducible] private local instance tensor (Y : Scheme.{u}) : MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.2
attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible
  FanoThreefolds.recognitionDivisorInvertible
variable {k : Type u} [Field k]

abbrev canonicalType {Z : Scheme.{u}} (i : Z ⟶ Plane k) (d : ℕ) :=
  Nonempty (relativeTop (i ≫ projToSpecCoeff k 15) d ≅ cutTwist i (2-(d:ℤ)))

private theorem hyperplane_adjunction {Z : Scheme.{u}} (i : Z ⟶ Plane k)
    (p : Z ⟶ Spec (.of k)) (z : (cutTwist i 1).sections) (reg : IsRegularSection _ _ z)
    (D : Z.IdealSheafData) (cut : zeroScheme Z (cutTwist i 1) (z.eval (op ⊤)) = D)
    (d : ℕ) [SmoothOfRelativeDimension (1+d) p] [SmoothOfRelativeDimension d (D.subschemeι ≫ p)]
    (a : ℤ) (up : relativeTop p (1+d) ≅ cutTwist i a) :
    Nonempty (relativeTop (D.subschemeι ≫ p) d ≅ cutTwist (D.subschemeι ≫ i) (a+1)) := by
  subst D
  let b := (zeroScheme Z (cutTwist i 1) (z.eval (op ⊤))).subschemeι
  let W := relativeTop (b ≫ p) d
  let T := cutTwist (b ≫ i)
  let pb (n : ℤ) := (Scheme.Modules.pullbackComp b i).app (twistingSheaf (polyGrading k 15) n)
  let adj := (cartierCanonical p d (cutTwist i 1) (cutTwist i (-1)) z reg
    (cutTwistProduct i (-1) 1 0 (by decide) ≪≫ cutTwistUnit i)).some
  let f : T a ≅ T (-1) ⊗ W := (pb a).symm ≪≫ (Scheme.Modules.pullback b).mapIso up.symm ≪≫
    adj ≪≫ whiskerRightIso (pb (-1)) W
  let ev := cutTwistProduct (b ≫ i) 1 (-1) 0 (by decide) ≪≫ cutTwistUnit (b ≫ i)
  exact ⟨(λ_ W).symm ≪≫ whiskerRightIso ev.symm W ≪≫ α_ (T 1) (T (-1)) W ≪≫
    whiskerLeftIso (T 1) f.symm ≪≫ cutTwistProduct (b ≫ i) 1 a (a+1) (by omega)⟩

/-- Adjunction for the actual smooth divisors in the flag. A point on its last
member also supplies nonemptiness of each prefix used to establish regularity. -/
theorem SmoothFlag.canonical {G : Scheme.{u}} {b : G ⟶ Plane k} [IsClosedImmersion b] {r d : ℕ}
    {Y : Scheme.{u}} {i : Y ⟶ Plane k} (flag : SmoothFlag b r i d)
    (sm : SmoothOfRelativeDimension r (b ≫ projToSpecCoeff k 15)) (integ : IsIntegral G)
    (initial : canonicalType b r) : 1 ≤ d → Nonempty Y → canonicalType i d := by
  induction flag with
  | base => exact fun _ _ => initial
  | @cut Z f d prev l news ih =>
    intro pos ne
    let D := stepIdeal f l
    let p := f ≫ projToSpecCoeff k 15
    letI : Nonempty D.subscheme := ne
    have nz : Nonempty Z := ne.map D.subschemeι.base
    letI : IsClosedImmersion f := prev.closed
    letI : IsIntegral Z := prev.integral sm integ (by omega) nz
    letI : SmoothOfRelativeDimension (d+1) p := prev.smoothDim sm
    letI : SmoothOfRelativeDimension d (D.subschemeι ≫ p) := news
    letI : SmoothOfRelativeDimension (1+d) p := (Nat.add_comm d 1) ▸ prev.smoothDim sm
    have up : Nonempty (relativeTop p (1+d) ≅ cutTwist f (2-((1+d:ℕ):ℤ))) := by
      simpa only [Nat.add_comm 1 d] using ih (by omega) nz
    have h := hyperplane_adjunction f p (cutSection f ⟨1,l⟩) (step_regular f l d)
      D (cutIdeal_eq_comap f ⟨1,l⟩) d _ up.some
    unfold canonicalType
    rw [Category.assoc,show 2-(d:ℤ) = 2-((1+d:ℕ):ℤ)+1 by omega]
    exact h

end
end FanoThreefolds.PanelE.GenusSeven.Flag
