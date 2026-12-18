import FanoThreefolds.DoubleCoverAlgebraIdentification
import FanoThreefolds.DoubleCoverAlgebraTrace
import FanoThreefolds.DoubleCoverAlgebraCore
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField
import FanoThreefolds.DoubleSolidGenerationFinite
import FanoThreefolds.DoubleSolidConstructionBranch

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ReflexiveModules
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds

attribute [local instance] doubleSolidCyclicLineInvertible doubleSolidTwistInvertible
@[instance_reducible] private noncomputable local instance traceRecognitionMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

private theorem coordinates_of_split {S X : Scheme.{u}} (π : X ⟶ S)
    (N : S.Modules) (i : N ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure X))
    (e : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ≅ doubleCoverStructure S ⊞ N)
    (e₀ : biprod.inl ≫ e.inv = doubleCoverUnitHom π)
    (e₁ : biprod.inr ≫ e.inv = i) (U : S.Opens) :
    Function.Bijective (fun p : Γ(S, U) × Γ(N, U) => π.app U p.1 + doubleCoverSectionFunction π i U p.2) := by
  let O : S.Modules := doubleCoverStructure S
  let V := op U
  let z : Γ(S, U) × Γ(N, U) ≃ (O ⊞ N).val.obj V := {
    toFun := fun p => _root_.SheafOfModules.biprodInl O N V p.1 + _root_.SheafOfModules.biprodInr O N V p.2
    invFun := fun p => (_root_.SheafOfModules.biprodFst O N V p, _root_.SheafOfModules.biprodSnd O N V p)
    left_inv := fun ⟨a, b⟩ => by
      apply Prod.ext
      · exact (map_add (_root_.SheafOfModules.biprodFst O N V) _ _).trans
          ((congrArg₂ (· + ·) (_root_.SheafOfModules.biprodFst_inl O N V a)
            (_root_.SheafOfModules.biprodFst_inr O N V b)).trans (add_zero a))
      · exact (map_add (_root_.SheafOfModules.biprodSnd O N V) _ _).trans
          ((congrArg₂ (· + ·) (_root_.SheafOfModules.biprodSnd_inl O N V a)
            (_root_.SheafOfModules.biprodSnd_inr O N V b)).trans (zero_add b))
    right_inv := _root_.SheafOfModules.biprodSections_total O N V }
  let ev := _root_.SheafOfModules.evaluation S.ringCatSheaf V
  have ec (p : Γ(S,U) × Γ(N,U)) : (ev.mapIso e.symm).toLinearEquiv (z p) =
      π.app U p.1 + doubleCoverSectionFunction π i U p.2 := by
    change e.inv.val.app V (_root_.SheafOfModules.biprodInl O N V p.1 +
      _root_.SheafOfModules.biprodInr O N V p.2) = _
    refine ((e.inv.val.app V).hom.map_add _ _).trans ?_
    exact congrArg₂ (fun a b : X.presheaf.obj (op (π ⁻¹ᵁ U)) => a + b)
      (congrArg (fun h : O ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) =>
        h.val.app V p.1) e₀)
      (congrArg (fun h : N ⟶ (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) =>
        h.val.app V p.2) e₁)
  exact (funext ec) ▸ (ev.mapIso e.symm).toLinearEquiv.bijective.comp z.bijective

/-- On a reduced source, a genuine odd line summand cannot have identically zero square. -/
theorem doubleSolid_equation_ne_zero {k : Type u} [Field k] {X : Scheme.{u}} [IsReduced X]
    (π : X ⟶ DoubleSolidBase k) (F : polyGrading k 3 4)
    (hA : HasQuarticPushforwardAlgebra π F) : F.val ≠ 0 := by
  intro h0
  obtain rfl : F = 0 := Subtype.ext h0
  let P := DoubleSolidBase k
  let L := doubleSolidTwist k 4
  let N := doubleSolidTwist k (-2)
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  obtain ⟨i, hi, hm⟩ := hA
  let p : P := genericPoint P
  obtain ⟨V,hpV,_,⟨b⟩⟩ := exists_affineOpen_dualBasisOne_of_isInvertible N p (show p ∈ (⊤ : P.Opens) from trivial)
  letI : Nonempty (V.1 : P.Opens) := ⟨⟨p,hpV⟩⟩
  let x := dualBasisSection N b
  have hx : x ≠ 0 := by
    intro hx0
    have h := evalAt_dualBasisSection b
    change evalAt N (dualBasisCoord N b) x = 1 at h
    rw [hx0] at h
    have hz : evalAt N (dualBasisCoord N b) (0 : Γ(N,V.1)) = (0 : Γ(P,V.1)) :=
      ((dualBasisCoord N b).app (op (Over.mk (𝟙 (V.1 : P.Opens))))).hom.map_zero
    exact (zero_ne_one : (0 : Γ(P,V.1)) ≠ 1) (hz.symm.trans h)
  have qzero : doubleSolidOddProduct (k := k) 0 V.1 x x = 0 := by
    have restricted : L.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op
        (degreeSection (polyGrading k 3) 4 0) = (0 : Γ(L,V.1)) :=
      (congrArg (L.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection_zero (polyGrading k 3) 4)).trans
        (L.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom.map_zero
    have ev (z : Γ(dualSheaf L,V.1)) : evalAt L z (L.presheaf.map (homOfLE le_top).op
        (degreeSection (polyGrading k 3) 4 0)) = (0 : Γ(P,V.1)) :=
      (congrArg (evalAt L z) restricted).trans (z.app (op (Over.mk (𝟙 (V.1 : P.Opens))))).hom.map_zero
    unfold doubleSolidOddProduct doubleSolidQuarticPairing
    exact ev _
  have hs : oddFunction π i V.1 x ^ 2 = 0 := (pow_two _).trans
    ((hm V.1 x x).trans ((congrArg (π.app V.1).hom qzero).trans (π.app V.1).hom.map_zero))
  have hz : oddFunction π i V.1 x = 0 := (show IsNilpotent (oddFunction π i V.1 x) from ⟨2,hs⟩).eq_zero
  have hodd0 : oddFunction π i V.1 0 = 0 := (i.val.app (op V.1)).hom.map_zero
  have hpair : ((0 : Γ(P,V.1)),x) = (0,0) := (hi V.1).1
    (congrArg (fun t : X.presheaf.obj (op (π ⁻¹ᵁ V.1)) => π.app V.1 0 + t) (hz.trans hodd0.symm))
  exact hx (congrArg Prod.snd hpair)

/-- The normalized trace, Picard group of the *base* projective space, and degree-two sections
recover the multiplication and the actual affine double cover over the given projection. -/
theorem quarticDoubleAlgebra_of_degreeTwoSections {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (π : X ⟶ DoubleSolidBase k) [IsFinite π]
    [rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2]
    (count : Module.finrank k (globalSectionsOverField k (π ≫ projToSpecCoeff k 3)
      ((Scheme.Modules.pullback π).obj (doubleSolidTwist k 2))) = 11) :
    ∃ F : polyGrading k 3 4, F.val ≠ 0 ∧ HasQuarticPushforwardAlgebra π F ∧
      ∃ e : X ≅ QuarticDoubleCover F, e.hom ≫ quarticDoubleProjection F = π := by
  let P := DoubleSolidBase k
  let p := projToSpecCoeff k 3
  let N : P.Modules := doubleSolidTwist k (-2)
  let O : P.Modules := doubleCoverStructure P
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 3
  letI : IsNormal P := isNormal_of_isRegular P (isRegular_of_smooth_over_field p)
  letI : Surjective π := Stacks.Morphisms.surjective_of_isFiniteLocallyFreeOfRank π 2 (by decide)
  let τ : (Scheme.Modules.pushforward π).obj (doubleCoverStructure X) ⟶ O := doubleCoverTrace p π
  have ht := doubleCoverTrace_retracts p π
  obtain ⟨b⟩ := doubleCoverKernel_iso_negTwo π rank τ ht count
  let i : N ⟶ _ := b.inv ≫ kernel.ι τ
  let e := doubleCoverKernelSplitting π τ ht ≪≫ biprod.mapIso (C := P.Modules) (Iso.refl O) b
  have e₀ : biprod.inl ≫ e.inv = doubleCoverUnitHom π := by
    simp [e] <;> exact doubleCoverKernelSplitting_even π τ ht
  have e₁ : biprod.inr ≫ e.inv = i := by
    simp [i, e, Category.assoc] <;> exact doubleCoverKernelSplitting_odd π τ ht
  have hτ : i ≫ τ = (0 : N ⟶ O) := by
    exact (Category.assoc b.inv (kernel.ι τ) τ).trans
      ((congrArg (fun f : kernel τ ⟶ O => b.inv ≫ f) (kernel.condition τ)).trans
        (comp_zero (f := b.inv) (Z := O)))
  obtain ⟨q, hq⟩ := exists_symmetricSquareEvaluation π i
  obtain ⟨F,hF⟩ := doubleSolidQuarticPairing_surjective k (q ≫ τ)
  have hA : HasQuarticPushforwardAlgebra π F := by
    refine ⟨i, coordinates_of_split π N i e e₀ e₁, ?_⟩
    intro U x y
    have zero (t : Γ(N,U)) : τ.val.app (op U) (oddFunction π i U t) = 0 :=
      congrArg (fun h : N ⟶ O => (h.val.app (op U) t : Γ(P,U))) hτ
    have rel := doubleCoverTrace_kernel_product p π U (oddFunction π i U x) (oddFunction π i U y) (zero x) (zero y)
    rw [rel]
    apply congrArg (π.app U)
    unfold doubleSolidOddProduct
    rw [hF]
    change τ.val.app (op U) (oddFunction π i U x * oddFunction π i U y) = τ.val.app (op U) _
    exact congrArg (τ.val.app (op U)) (hq U x y).symm
  exact ⟨F, doubleSolid_equation_ne_zero π F hA, hA, quarticCoverIsoOfPushforwardAlgebra π F hA⟩

/-- The approved intrinsic invariants and a supplied complete degree-two map suffice for the actual
quartic equation and cyclic-cover isomorphism, with the original map as structure morphism. -/
theorem quarticDoubleAlgebra_of_completeMap {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (degree : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2)
    (π : X ⟶ DoubleSolidBase k) (map : HasCompleteDoubleSolidMap s H π) :
    ∃ F : polyGrading k 3 4, F.val ≠ 0 ∧ HasQuarticPushforwardAlgebra π F ∧
      ∃ e : X ≅ QuarticDoubleCover F, e.hom ≫ quarticDoubleProjection F = π := by
  obtain ⟨tri,⟨pol⟩,_,fin,_,rank⟩ := map
  letI : IsFinite π := fin
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := rank
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  apply quarticDoubleAlgebra_of_degreeTwoSections
  rw [tri]
  let A := polyGrading k 3
  let P := DoubleSolidBase k
  let L := doubleSolidTwist k 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback π).obj L) := isInvertible_pullbackObj π L
  let pol₂ : (Scheme.Modules.pullback π).obj (doubleSolidTwist k 2) ≅ Stacks.Ample.tensorPowModule X H 2 :=
    (Scheme.Modules.pullback π).mapIso (Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf A
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) 2).symm ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso π L 2 ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.tensorPowModuleIsoOfIsoInt X _ H pol 2
  have count := (indexTwoHilbertStatement_proved k X s hd H ample square).2.2.2
  rw [degree] at count
  have h := finrank_cohomologyOverField_eq_of_iso k s pol₂ 0
  rw [← finrank_globalSectionsOverField, ← finrank_globalSectionsOverField] at h
  omega

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u

namespace FanoThreefolds

/-- The complete hyperplane system of an intrinsic degree-two index-two threefold is
the double cover of its projective three-space branched along a smooth quartic. -/
theorem intrinsicQuarticDoubleSolidStatement_proved : IntrinsicQuarticDoubleSolidStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample square cube
  obtain ⟨π, complete⟩ := exists_completeDoubleSolidMap s hd H ample square cube
  obtain ⟨F, nonzero, algebra, e, overBase⟩ :=
    quarticDoubleAlgebra_of_completeMap s hd H ample square cube π complete
  have triangle : e.hom ≫ (quarticDoubleProjection F ≫ projToSpecCoeff k 3) = s := by
    rw [← Category.assoc, overBase, complete.1]
  have smooth : Smooth (quarticDoubleProjection F ≫ projToSpecCoeff k 3) := by
    have fac : e.inv ≫ s = quarticDoubleProjection F ≫ projToSpecCoeff k 3 := by
      rw [← triangle, Iso.inv_hom_id_assoc]
    rw [← fac]
    infer_instance
  exact ⟨doubleSolidSectionCount s hd H ample square cube, doubleSolidGlobalGeneration s hd H ample square cube,
    π, complete, F, nonzero, doubleSolid_branch_smooth_of_smooth F nonzero smooth,
    doubleSolid_quartic_branch_agreement F nonzero, algebra, e, overBase⟩

end FanoThreefolds

end

