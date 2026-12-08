import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorPicardGeneration
import StacksFrontier.AlgebraicGeometry.PicardUFD.AffineScheme

open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds.PanelB

/-- If the complement of an integral Cartier divisor is affine with factorial coordinate
ring, the class of that particular divisor generates the entire integral Picard group. -/
theorem picard_generated_of_affine_factorial_complement {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (E : X.IdealSheafData)
    [IsIntegral E.subscheme] [Stacks.Divisors.IsEffectiveCartierDivisor E]
    (aff : IsAffine (Scheme.Opens.toScheme E.support.compl)) (dom : IsDomain Γ((Scheme.Opens.toScheme E.support.compl), ⊤))
    (uf : UniqueFactorizationMonoid Γ((Scheme.Opens.toScheme E.support.compl), ⊤)) :
    Function.Surjective (fun n : ℤ => n • Stacks.Divisors.picardClass E) := by
  classical
  let U := (Scheme.Opens.toScheme E.support.compl)
  letI : IsAffine U := aff
  letI : IsDomain Γ(U, ⊤) := dom
  letI : UniqueFactorizationMonoid Γ(U, ⊤) := uf
  letI : GCDMonoid Γ(U, ⊤) := UniqueFactorizationMonoid.toGCDMonoid _
  apply surjective_zsmul_picardClass_of_subsingleton_picardGroup_compl E
  apply Scheme.subsingleton_picardGroup
  intro L invL
  letI := invL
  exact Stacks.PicardUFD.isTrivial_of_isInvertible_of_isAffine U L

end FanoThreefolds.PanelB
