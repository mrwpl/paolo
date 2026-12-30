import RationalCurves.EveryPoint.Target

/-! Independent spelling of both the image intersection and every incidence,
with the double dual, split locus, Cartier zero cycle and intrinsic tangent test. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint

local instance filled (Y : Scheme.{u}) [Nonempty Y] :
    Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y,trivial⟩⟩

def Expanded : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
    [Smooth (X ↘ Spec (CommRingCat.of K))] {V : X.Modules} [V.IsCoherent]
    (i : V ⟶ dualSheaf (Omega (X ↘ Spec (CommRingCat.of K)))) [Mono i]
    (C : SmoothProjectiveCurve K) (f : C.carrier ⟶ X),
    IsProjectiveOver K X →
    f ≫ (X ↘ Spec (CommRingCat.of K)) = (C.carrier ↘ Spec (CommRingCat.of K)) →
    (∃ a b : C.carrier, f a ≠ f b) →
    (Limits.cokernel i).IsTorsionFree →
    (∃ x : X, (∃ c : C.carrier, f c = x) ∧
      x ∈ (⨆ r : ℕ, ⨆ W : {W : X.Opens // Nonempty (Pfaffian.SplitFrame i W r)}, W.val)) →
    (∃ d : ℤ,
      (let Y : AlgebraicGeometry.Proj.SchemeOver K :=
         ⟨C.carrier,C.carrier ↘ Spec (CommRingCat.of K)⟩
       let M := (Scheme.Modules.pullback f).obj
         (moduleSheafDual (moduleSheafDual (moduleExteriorPower X V
           (rankAtStalk V (genericPoint X)))))
       ∃ hI : IsIntegral Y.scheme, ∃ hN : IsNoetherian Y.scheme, ∃ hP : IsProper Y.toBase,
       ∃ dim : topologicalKrullDim Y.scheme ≤ 1,
         letI : IsIntegral Y.scheme := hI
         letI : IsNoetherian Y.scheme := hN
         letI : IsProper Y.toBase := hP
         ∃ s : M.presheaf.stalk (genericPoint Y.scheme),
         ∃ P : AlgebraicGeometry.Divisors.LineCartierPresentation Y M s,
           rawZeroCycleDegree Y.toBase (P.cartier.zeroCycle dim) = d) ∧ 0 < d) →
    (CharZero K ∨ IsIso i) →
    ∀ x : X, (∃ c : C.carrier, f c = x) →
      x ∈ (⨆ r : ℕ, ⨆ W : {W : X.Opens // Nonempty (Pfaffian.SplitFrame i W r)}, W.val) →
      IsClosed ({x} : Set X) →
      ∃ Z : IntegralCurve K X,
        (∃ e : Z.carrier.functionField ≃+* RatFunc K,
          ∀ a : K, e (Z.carrier.germToFunctionField ⊤
            (fieldOn K (⊤ : Z.carrier.Opens) a)) = algebraMap K (RatFunc K) a) ∧
        (∃ U : X.Opens, IsAffineOpen U ∧
          U ≤ (⨆ r : ℕ, ⨆ B : {B : X.Opens // Nonempty (Pfaffian.SplitFrame i B r)}, B.val) ∧
          ∃ hg : Z.ι (genericPoint Z.carrier) ∈ U,
            letI : Nonempty (Z.ι ⁻¹ᵁ U) := ⟨⟨genericPoint Z.carrier,hg⟩⟩
            letI : Algebra K Z.carrier.functionField :=
              ((Z.carrier.germToFunctionField ⊤).hom.comp
                (fieldOn K (⊤ : Z.carrier.Opens))).toAlgebra
            let g := (Z.carrier.germToFunctionField (Z.ι ⁻¹ᵁ U)).hom.comp (Z.ι.app U).hom
            (∃ (D : Derivation K Z.carrier.functionField Z.carrier.functionField)
              (a : Γ(X,U)), D (g a) ≠ 0) ∧
            ∀ D : Derivation K Z.carrier.functionField Z.carrier.functionField,
              ∃ m : ℕ, ∃ v : Fin m → Γ(V,U), ∃ t : Fin m → Z.carrier.functionField,
              ∀ a : Γ(X,U), D (g a) = ∑ j, g (dualPair (i.app U (v j)) le_rfl
                (Tangent.d (X ↘ Spec (CommRingCat.of K)) a)) * t j) ∧
        ∃ y : Z.carrier, Z.ι y = x

end EveryPoint
end
end RationalCurves
