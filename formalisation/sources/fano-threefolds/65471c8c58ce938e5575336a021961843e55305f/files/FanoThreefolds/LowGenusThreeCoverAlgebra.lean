import FanoThreefolds.LowGenusThreeQuadraticAlgebra
import FanoThreefolds.PanelEDoubleQuadricGeometry
import FanoThreefolds.DoubleCoverAlgebraTrace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ReflexiveModules

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.LowGenus
open PanelE
attribute [local instance] doubleQuadricCyclicInvertible

private theorem quadricPairing_surjective {k : Type u} [Field k] {Q : Scheme.{u}}
    (i : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) :
    Function.Surjective (doubleQuadricPairing i) := by
  intro σ
  let L := restrictedTwist i 4
  let e := doubleQuadricSquareDualIso i
  obtain ⟨b,hb⟩ := exists_globalSection_of_dualFunctional L (e.inv ≫ σ)
  refine ⟨b, ?_⟩
  change e.hom ≫ dualEvalHom L b = σ
  rw [hb]
  exact e.hom_inv_id_assoc σ

private theorem zeroQuartic_product {k : Type u} [Field k] {Q : Scheme.{u}}
    (i : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) (U : Q.Opens)
    (x y : Γ(restrictedTwist i (-2),U)) :
    let D := MMP.Mori.cyclicCoverSituation (restrictedTwist i (-2))
    let h := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
    (doubleQuadricPairing i 0).val.app (op U) ((D.symmetricAlgebra.mul 1 1).app (op U) (h x) (h y)) = 0 := by
  let L := restrictedTwist i 4
  let D := MMP.Mori.cyclicCoverSituation (restrictedTwist i (-2))
  let h := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
  let t := (doubleQuadricSquareDualIso i).hom.val.app (op U)
    ((D.symmetricAlgebra.mul 1 1).app (op U) (h x) (h y))
  let r := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  change dualEvalLinearMap L t (r 0) = 0
  exact (congrArg (dualEvalLinearMap L t) r.hom.map_zero).trans (dualEvalLinearMap L t).map_zero

set_option maxRecDepth 4096 in
/-- The actual trace kernel and multiplication of the supplied map give its nonzero quartic branch
section and its sheaf-of-algebras description, including the non-étale fibres. -/
theorem quarticBranchAlgebraOfKernel {k : Type u} [Field k] [CharZero k] {Q X : Scheme.{u}}
    [IsIntegral Q] [IsNormal Q] [IsIntegral X] (i : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (π : X ⟶ Q) [IsDominant π] [IsFinite π] [Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2]
    (kernelIso : Nonempty (kernel (doubleCoverTrace (i ≫ projToSpecCoeff k 4) π) ≅
      restrictedTwist i (-2))) :
    ∃ b : Γ(restrictedTwist i 4,⊤), b ≠ 0 ∧ HasDoubleQuadricAlgebra i π b := by
  classical
  let q := i ≫ projToSpecCoeff k 4
  let τ := doubleCoverTrace q π
  obtain ⟨e⟩ := kernelIso
  let N := restrictedTwist i (-2)
  let O := doubleCoverStructure Q
  let odd : N ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) := e.inv ≫ kernel.ι τ
  let rt := doubleCoverTrace_retracts q π
  let B := doubleCoverKernelSplitting π τ rt ≪≫
    biprod.mapIso (C := Q.Modules) (Iso.refl O) e
  have evenId : biprod.inl ≫ B.inv = doubleCoverUnitHom π := by
    simp [B] <;> exact doubleCoverKernelSplitting_even π τ rt
  have oddId : biprod.inr ≫ B.inv = odd := by
    simp [B,odd,Category.assoc] <;> exact doubleCoverKernelSplitting_odd π τ rt
  have kerEq : odd ≫ τ = (0 : N ⟶ O) :=
    (Category.assoc e.inv (kernel.ι τ) τ).trans <|
      (congrArg (fun f : kernel τ ⟶ O => e.inv ≫ f) (kernel.condition τ)).trans (comp_zero (f := e.inv))
  obtain ⟨m,square⟩ := quadraticOdd_squareEvaluation π N odd
  obtain ⟨b,pairing⟩ := quadricPairing_surjective i (m ≫ τ)
  let D := MMP.Mori.cyclicCoverSituation N
  have product (U : Q.Opens) (x y : Γ(N,U)) :
      let h := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op U)
      doubleCoverSectionFunction π odd U x * doubleCoverSectionFunction π odd U y =
        π.app U ((doubleQuadricPairing i b).val.app (op U)
          ((D.symmetricAlgebra.mul 1 1).app (op U) (h x) (h y))) := by
    have tr (a : Γ(N,U)) : τ.val.app (op U) (doubleCoverSectionFunction π odd U a) = 0 :=
      congrArg (fun f : N ⟶ O => (f.val.app (op U) a : Γ(Q,U))) kerEq
    refine (doubleCoverTrace_kernel_product q π U _ _ (tr x) (tr y)).trans <|
      congrArg (π.app U).hom ?_
    rw [pairing]
    exact congrArg (τ.val.app (op U)) (square U x y).symm
  have nonzero : b ≠ 0 := by
    intro hb
    let z := genericPoint Q
    obtain ⟨V,hz,_,⟨v⟩⟩ :=
      exists_affineOpen_dualBasisOne_of_isInvertible N z (show z ∈ (⊤ : Q.Opens) from trivial)
    letI : Nonempty (V.1 : Q.Opens) := ⟨⟨z,hz⟩⟩
    let x := dualBasisSection N v
    let t : Γ(X,π ⁻¹ᵁ V.1) := doubleCoverSectionFunction π odd V.1 x
    let w := (D.symmetricPieceIsoTensorPower 1).inv.val.app (op V.1) x
    let a : Γ(Q,V.1) := (doubleQuadricPairing i 0).val.app (op V.1)
      ((D.symmetricAlgebra.mul 1 1).app (op V.1) w w)
    have ha : a = 0 := zeroQuartic_product i V.1 x x
    have hp : t * t = (π.app V.1).hom a := by
      simpa only [hb] using product V.1 x x
    have hp0 : (π.app V.1).hom a = 0 :=
      (congrArg (π.app V.1).hom ha).trans (π.app V.1).hom.map_zero
    have ht2 : t ^ 2 = 0 := (pow_two t).trans (hp.trans hp0)
    have ht : t = 0 := (show IsNilpotent t from ⟨2,ht2⟩).eq_zero
    let pr : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ⟶ N :=
      B.hom ≫ (biprod.snd : O ⊞ N ⟶ N)
    have retractOdd : odd ≫ pr = 𝟙 N := by
      rw [← oddId]
      simp [pr, Category.assoc]
      exact biprod.inr_snd (C := Q.Modules) (X := O) (Y := N)
    have recover : pr.val.app (op V.1) t = x :=
      congrArg (fun g : N ⟶ N => (g.val.app (op V.1) x : Γ(N,V.1))) retractOdd
    have hx : x = 0 := recover.symm.trans <|
      (congrArg (fun z : Γ(X,π ⁻¹ᵁ V.1) => (pr.val.app (op V.1) z : Γ(N,V.1))) ht).trans
        (pr.val.app (op V.1)).hom.map_zero
    have hv : dualEvalLinearMap N (dualBasisCoord N v) x = (1 : Γ(Q,V.1)) := evalAt_dualBasisSection v
    rw [hx,map_zero] at hv
    exact zero_ne_one hv
  refine ⟨b,nonzero,?_⟩
  change Nonempty (Stacks.AffineAlgebraEquivalence.pushforwardAlgebra π ≅
    MMP.Mori.cyclicCoverAlgebra N 2 (doubleQuadricPairing i b))
  apply cyclicAlgebra_of_oddProduct π N (doubleQuadricPairing i b) odd B evenId oddId
  intro U x y
  exact product U x y

end FanoThreefolds.LowGenus
