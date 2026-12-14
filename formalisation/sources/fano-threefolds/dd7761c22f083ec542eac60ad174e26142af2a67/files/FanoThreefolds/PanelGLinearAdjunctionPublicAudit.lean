import FanoThreefolds

universe u v w i j

namespace FanoThreefolds.PanelG
#check linearAvoidanceStatement_proved.{u,v,w,i,j}
example : LinearAvoidanceStatement.{u,v,w,i,j} := linearAvoidanceStatement_proved.{u,v,w,i,j}
example : ExpandedLinearAvoidance.{u,v,w,i,j} := linearAvoidanceStatement_proved.{u,v,w,i,j}
end FanoThreefolds.PanelG

namespace FanoThreefolds.PanelG.RegularCut
#check regularCutInterface_proved.{u}
example : RegularCutInterfaceStatement.{u} := regularCutInterface_proved.{u}
end FanoThreefolds.PanelG.RegularCut

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open scoped BigOperators

namespace FanoThreefolds.PanelG.RegularCut

@[instance_reducible] noncomputable local instance publicChecksTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

example :
    (∀ (S Y X : Scheme.{u}) (j : X ⟶ Y) [IsImmersion j] (p : Y ⟶ S) (c e : ℕ)
    [SmoothOfRelativeDimension (c + e) p] [SmoothOfRelativeDimension e (j ≫ p)],
    Nonempty ((Scheme.Modules.pullback j).obj (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) ((c + e : ℕ) : ℤ)) ≅
      Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf j) (c : ℤ) ⊗ Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (j ≫ p)) (e : ℤ))) := conormalAdjunction_proved.{u}

example :
    (∀ (Y : Scheme.{u}) (L M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    [Stacks.Ample.IsInvertibleModule Y M] (t : L.sections),
    IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t → (M ⊗ L ≅ 𝟙_ Y.Modules) →
    let D := zeroScheme Y L (t.eval (op ⊤))
    Nonempty (Stacks.Conormal.conormalSheaf D.subschemeι ≅ (Scheme.Modules.pullback D.subschemeι).obj M)) := cartierConormal_proved.{u}

example :
    (∀ (k : Type u) [Field k] (Y Z : Scheme.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p]
    (j : Z ⟶ Y) [IsClosedImmersion j] (n : ℕ) (hd : topologicalKrullDim Z ≤ (n+1 : ℕ))
    (L : Fin (n+1) → Y.Modules) [∀ a, Stacks.Ample.IsInvertibleModule Y (L a)],
    let B := (Scheme.Modules.pullback j).obj (L 0)
    letI : Stacks.Ample.IsInvertibleModule Z B := isInvertible_pullbackObj j (L 0)
    ∀ t : B.sections, IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property t →
    let D := zeroScheme Z B (t.eval (op ⊤))
    ∃ h : topologicalKrullDim D.subscheme ≤ n,
      intersectionNumber k p j (n+1) hd L =
        intersectionNumber k p (D.subschemeι ≫ j) n h (fun a => L a.succ)) := cartierIntersection_proved.{u}

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 5000 in
example :
    (∀ (k : Type u) [Field k] (N c e : ℕ) (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i))
    (X : Scheme.{u}) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    [SmoothOfRelativeDimension e (j ≫ projToSpecCoeff k N)],
    c + e = N → (∀ i, 0 < d i) →
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (List.ofFn fun i => (F i : MvPolynomial (Fin (N+1)) k)) →
    j.ker = ⨆ i, zeroScheme (AlgebraicGeometry.Proj (polyGrading k N)) (twistingSheaf (polyGrading k N) (d i : ℤ)) (degreeSection (polyGrading k N) (d i) (F i)) →
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (j ≫ projToSpecCoeff k N)) (e : ℤ) ≅ (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) ((∑ i, (d i : ℤ)) - ((N : ℤ)+1)))) ∧
      ∃ hd : topologicalKrullDim X ≤ e,
        selfIntersectionNumber k (j ≫ projToSpecCoeff k N) (𝟙 X) e hd ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) 1)) = ∏ i, (d i : ℤ)) := projectiveCompleteIntersection_proved.{u}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
example :
    ((∀ (S Y X : Scheme.{u}) (j : X ⟶ Y) [IsImmersion j] (p : Y ⟶ S) (c e : ℕ)
    [SmoothOfRelativeDimension (c + e) p] [SmoothOfRelativeDimension e (j ≫ p)],
    Nonempty ((Scheme.Modules.pullback j).obj (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) ((c + e : ℕ) : ℤ)) ≅
      Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf j) (c : ℤ) ⊗ Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (j ≫ p)) (e : ℤ)))) ∧
    ((∀ (Y : Scheme.{u}) (L M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    [Stacks.Ample.IsInvertibleModule Y M] (t : L.sections),
    IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t → (M ⊗ L ≅ 𝟙_ Y.Modules) →
    let D := zeroScheme Y L (t.eval (op ⊤))
    Nonempty (Stacks.Conormal.conormalSheaf D.subschemeι ≅ (Scheme.Modules.pullback D.subschemeι).obj M))) ∧
    ((∀ (k : Type u) [Field k] (Y Z : Scheme.{u}) (p : Y ⟶ Spec (.of k)) [IsProper p]
    (j : Z ⟶ Y) [IsClosedImmersion j] (n : ℕ) (hd : topologicalKrullDim Z ≤ (n+1 : ℕ))
    (L : Fin (n+1) → Y.Modules) [∀ a, Stacks.Ample.IsInvertibleModule Y (L a)],
    let B := (Scheme.Modules.pullback j).obj (L 0)
    letI : Stacks.Ample.IsInvertibleModule Z B := isInvertible_pullbackObj j (L 0)
    ∀ t : B.sections, IsRegularSection Z.sheaf.obj Z.ringCatSheaf.property t →
    let D := zeroScheme Z B (t.eval (op ⊤))
    ∃ h : topologicalKrullDim D.subscheme ≤ n,
      intersectionNumber k p j (n+1) hd L =
        intersectionNumber k p (D.subschemeι ≫ j) n h (fun a => L a.succ))) ∧
    ((∀ (k : Type u) [Field k] (N c e : ℕ) (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i))
    (X : Scheme.{u}) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    [SmoothOfRelativeDimension e (j ≫ projToSpecCoeff k N)],
    c + e = N → (∀ i, 0 < d i) →
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (List.ofFn fun i => (F i : MvPolynomial (Fin (N+1)) k)) →
    j.ker = ⨆ i, zeroScheme (AlgebraicGeometry.Proj (polyGrading k N)) (twistingSheaf (polyGrading k N) (d i : ℤ)) (degreeSection (polyGrading k N) (d i) (F i)) →
    Nonempty (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials (j ≫ projToSpecCoeff k N)) (e : ℤ) ≅ (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) ((∑ i, (d i : ℤ)) - ((N : ℤ)+1)))) ∧
      ∃ hd : topologicalKrullDim X ≤ e,
        selfIntersectionNumber k (j ≫ projToSpecCoeff k N) (𝟙 X) e hd ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k N) 1)) = ∏ i, (d i : ℤ))) := regularCutInterface_proved.{u}

end FanoThreefolds.PanelG.RegularCut

end

#check FanoThreefolds.PanelG.linearKernelBounds_proved
#check FanoThreefolds.PanelG.linearFiniteAvoidance_proved
#check FanoThreefolds.PanelG.linearRelativeAvoidance_proved
#check FanoThreefolds.PanelG.linearSimultaneousKernels_proved
#check FanoThreefolds.PanelG.linearKernelVector_avoiding_of_rankTests
#check FanoThreefolds.PanelG.linearAvoidanceStatement_proved
#check FanoThreefolds.PanelG.RegularCut.cutBaseInvertible
#check FanoThreefolds.PanelG.RegularCut.cutTwistInvertible
#check FanoThreefolds.PanelG.RegularCut.intersectionNumber_composite_restrict
#check FanoThreefolds.PanelG.RegularCut.intersectionNumber_restricted_source
#check FanoThreefolds.PanelG.RegularCut.intersectionNumber_of_iso_over
#check FanoThreefolds.PanelG.RegularCut.formsIdeal_nil
#check FanoThreefolds.PanelG.RegularCut.formsIdeal_snoc
#check FanoThreefolds.PanelG.RegularCut.cutIdeal_eq_comap
#check FanoThreefolds.PanelG.RegularCut.cutIdeal_comp_ker
#check FanoThreefolds.PanelG.RegularCut.CutTower.closedImmersion
#check FanoThreefolds.PanelG.RegularCut.cutTower_of_same_kernel
#check FanoThreefolds.PanelG.RegularCut.regularPrefix
#check FanoThreefolds.PanelG.RegularCut.cutTower_of_prefix_regular
#check FanoThreefolds.PanelG.RegularCut.formsIdeal_ofFn
#check FanoThreefolds.PanelG.RegularCut.regular_append_dehom_cancel
#check FanoThreefolds.PanelG.RegularCut.formsIdeal_chart_kernel
#check FanoThreefolds.PanelG.RegularCut.regular_cutSection_of_regular_append
#check FanoThreefolds.PanelG.RegularCut.conormalAdjunction_proved
#check FanoThreefolds.PanelG.RegularCut.cartierConormal_proved
#check FanoThreefolds.PanelG.RegularCut.cartierIntersection_proved
#check FanoThreefolds.PanelG.RegularCut.totalDegree_snoc
#check FanoThreefolds.PanelG.RegularCut.CutTower.conormalData
#check FanoThreefolds.PanelG.RegularCut.totalDegree_formList
#check FanoThreefolds.PanelG.RegularCut.projectiveCutTower
#check FanoThreefolds.PanelG.RegularCut.canonicalOfTower
#check FanoThreefolds.PanelG.RegularCut.projectiveCompleteIntersectionCanonical
#check FanoThreefolds.PanelG.RegularCut.polynomialProj_dimension
#check FanoThreefolds.PanelG.RegularCut.polynomialProj_hyperplaneDegree
#check FanoThreefolds.PanelG.RegularCut.projectiveRegularCut_degree_step
#check FanoThreefolds.PanelG.RegularCut.CutTower.hyperplaneDegree
#check FanoThreefolds.PanelG.RegularCut.projectiveCompleteIntersectionDegree
#check FanoThreefolds.PanelG.RegularCut.cartierCanonical
#check FanoThreefolds.PanelG.RegularCut.projectiveCompleteIntersection_proved
#check FanoThreefolds.PanelG.RegularCut.regularCutInterface_proved
#check FanoThreefolds.PanelG.RegularCut.completeIntersectionThreefold

#print axioms FanoThreefolds.PanelG.LinearKernelBounds
#print axioms FanoThreefolds.PanelG.LinearFiniteAvoidance
#print axioms FanoThreefolds.PanelG.LinearRelativeAvoidance
#print axioms FanoThreefolds.PanelG.LinearSimultaneousKernels
#print axioms FanoThreefolds.PanelG.LinearAvoidanceStatement
#print axioms FanoThreefolds.PanelG.ExpandedLinearAvoidance
#print axioms FanoThreefolds.PanelG.linearKernelBounds_proved
#print axioms FanoThreefolds.PanelG.linearFiniteAvoidance_proved
#print axioms FanoThreefolds.PanelG.linearRelativeAvoidance_proved
#print axioms FanoThreefolds.PanelG.linearSimultaneousKernels_proved
#print axioms FanoThreefolds.PanelG.linearKernelVector_avoiding_of_rankTests
#print axioms FanoThreefolds.PanelG.linearAvoidanceStatement_proved
#print axioms FanoThreefolds.PanelG.RegularCut.relativeTop
#print axioms FanoThreefolds.PanelG.RegularCut.cutTwist
#print axioms FanoThreefolds.PanelG.RegularCut.cutBaseInvertible
#print axioms FanoThreefolds.PanelG.RegularCut.cutTwistInvertible
#print axioms FanoThreefolds.PanelG.RegularCut.equationIdeal
#print axioms FanoThreefolds.PanelG.RegularCut.ConormalAdjunctionStatement
#print axioms FanoThreefolds.PanelG.RegularCut.CartierConormalStatement
#print axioms FanoThreefolds.PanelG.RegularCut.CartierIntersectionStatement
#print axioms FanoThreefolds.PanelG.RegularCut.ProjectiveCompleteIntersectionStatement
#print axioms FanoThreefolds.PanelG.RegularCut.RegularCutInterfaceStatement
#print axioms FanoThreefolds.PanelG.RegularCut.intersectionNumber_composite_restrict
#print axioms FanoThreefolds.PanelG.RegularCut.intersectionNumber_restricted_source
#print axioms FanoThreefolds.PanelG.RegularCut.intersectionNumber_of_iso_over
#print axioms FanoThreefolds.PanelG.RegularCut.Form
#print axioms FanoThreefolds.PanelG.RegularCut.formsIdeal
#print axioms FanoThreefolds.PanelG.RegularCut.cutSection
#print axioms FanoThreefolds.PanelG.RegularCut.cutIdeal
#print axioms FanoThreefolds.PanelG.RegularCut.CutTower
#print axioms FanoThreefolds.PanelG.RegularCut.formsIdeal_nil
#print axioms FanoThreefolds.PanelG.RegularCut.formsIdeal_snoc
#print axioms FanoThreefolds.PanelG.RegularCut.cutIdeal_eq_comap
#print axioms FanoThreefolds.PanelG.RegularCut.cutIdeal_comp_ker
#print axioms FanoThreefolds.PanelG.RegularCut.CutTower.closedImmersion
#print axioms FanoThreefolds.PanelG.RegularCut.cutTower_of_same_kernel
#print axioms FanoThreefolds.PanelG.RegularCut.regularPrefix
#print axioms FanoThreefolds.PanelG.RegularCut.cutTower_of_prefix_regular
#print axioms FanoThreefolds.PanelG.RegularCut.formsIdeal_ofFn
#print axioms FanoThreefolds.PanelG.RegularCut.regular_append_dehom_cancel
#print axioms FanoThreefolds.PanelG.RegularCut.formsIdeal_chart_kernel
#print axioms FanoThreefolds.PanelG.RegularCut.regular_cutSection_of_regular_append
#print axioms FanoThreefolds.PanelG.RegularCut.determinantOfExact
#print axioms FanoThreefolds.PanelG.RegularCut.conormalAdjunction_proved
#print axioms FanoThreefolds.PanelG.RegularCut.cartierConormal_proved
#print axioms FanoThreefolds.PanelG.RegularCut.cartierIntersection_proved
#print axioms FanoThreefolds.PanelG.RegularCut.totalDegree
#print axioms FanoThreefolds.PanelG.RegularCut.totalDegree_snoc
#print axioms FanoThreefolds.PanelG.RegularCut.cutTwistProduct
#print axioms FanoThreefolds.PanelG.RegularCut.cutTwistUnit
#print axioms FanoThreefolds.PanelG.RegularCut.CutTower.conormalData
#print axioms FanoThreefolds.PanelG.RegularCut.formList
#print axioms FanoThreefolds.PanelG.RegularCut.totalDegree_formList
#print axioms FanoThreefolds.PanelG.RegularCut.projectiveCutTower
#print axioms FanoThreefolds.PanelG.RegularCut.canonicalOfTower
#print axioms FanoThreefolds.PanelG.RegularCut.projectiveCompleteIntersectionCanonical
#print axioms FanoThreefolds.PanelG.RegularCut.polynomialProj_dimension
#print axioms FanoThreefolds.PanelG.RegularCut.polynomialProj_hyperplaneDegree
#print axioms FanoThreefolds.PanelG.RegularCut.projectiveRegularCut_degree_step
#print axioms FanoThreefolds.PanelG.RegularCut.CutTower.hyperplaneDegree
#print axioms FanoThreefolds.PanelG.RegularCut.projectiveCompleteIntersectionDegree
#print axioms FanoThreefolds.PanelG.RegularCut.cartierCanonical
#print axioms FanoThreefolds.PanelG.RegularCut.projectiveCompleteIntersection_proved
#print axioms FanoThreefolds.PanelG.RegularCut.regularCutInterface_proved
#print axioms FanoThreefolds.PanelG.RegularCut.completeIntersectionThreefold
