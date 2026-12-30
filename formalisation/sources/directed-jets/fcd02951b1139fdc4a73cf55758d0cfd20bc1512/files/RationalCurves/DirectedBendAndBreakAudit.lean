import RationalCurves.DirectedBendAndBreak

/-! Independent ascription of the full directed-jets theorem. Expand the double dual, Cartier degree, split locus, rationality and generic tangent-span condition. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
open Cone AlgebraicGeometry.Intersection
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6600

variable {K : Type u} [Field K] [IsAlgClosed K]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))] [IsIntegral X]
  [Smooth (X ↘ Spec (CommRingCat.of K))] {V : X.Modules} [V.IsCoherent]
  (i : V ⟶ dualSheaf (Omega (X ↘ Spec (CommRingCat.of K)))) [Mono i]
  (C : SmoothProjectiveCurve K) (f : C.carrier ⟶ X)

local instance filled (Y : Scheme.{u}) [Nonempty Y] :
    Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y,trivial⟩⟩

theorem directed_bend_and_break_expanded (hX : IsProjectiveOver K X)
    (hf : f ≫ (X ↘ Spec (CommRingCat.of K)) = (C.carrier ↘ Spec (CommRingCat.of K)))
    (hn : ∃ a b : C.carrier, f a ≠ f b)
    (hs : (Limits.cokernel i).IsTorsionFree)
    (hreg : letI : IsIntegral C.carrier := C.isIntegral
            f (genericPoint C.carrier) ∈
              (⨆ r : ℕ, ⨆ W : {W : X.Opens // Nonempty (Pfaffian.SplitFrame i W r)}, W.val))
    (hpos : ∃ d : ℤ,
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
           rawZeroCycleDegree Y.toBase (P.cartier.zeroCycle dim) = d) ∧ 0 < d)
    (hc : CharZero K ∨ IsIso i) :
    IsIntegral f.image ∧ ∃ W : f.image.Opens, Nonempty W ∧
    ∀ x ∈ W, IsClosed ({x} : Set f.image) →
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
        ∃ y : Z.carrier, Z.ι y = f.imageι x :=
  directed_bend_and_break i C f hX hf hn hs hreg hpos hc

#check directed_bend_and_break
#check directed_bend_and_break_expanded
#print axioms directed_bend_and_break
#print axioms directed_bend_and_break_expanded
end
end RationalCurves
