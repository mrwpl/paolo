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

example : FanoThreefolds.PanelE.GeneralAnticanonicalStatement.{u} =
    FanoThreefolds.PanelE.Audit.ExpandedGeneralAnticanonical.{u} := rfl

section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE

example {Y : Scheme.{u}} (S : Y.IdealSheafData) (hS : Stacks.Divisors.IsEffectiveCartierDivisor S)
    (C : S.subscheme.IdealSheafData) (hC : Stacks.Divisors.IsEffectiveCartierDivisor C)
    (z : C.subscheme) :
    let a := (C.subschemeι ≫ S.subschemeι) z
    let I := AlgebraicGeometry.IdealSheafData.stalk (C.subschemeι ≫ S.subschemeι).ker a
    (I ^ 2).colon (AlgebraicGeometry.IdealSheafData.stalk S a) = I :=
  nestedCartier_square_colon_at_point S hS C hC z

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveChart (subschemeChart)

example {K : Type u} [Field K] [IsAlgClosed K] {V W T : Scheme.{u}}
    (sV : V ⟶ Spec (.of K)) [IsProper sV] (L : V.Modules) {n : ℕ}
    (π : V ⟶ W) (i : W ⟶ AlgebraicGeometry.Proj (polyGrading K n)) [IsClosedImmersion i]
    (overK : (π ≫ i) ≫ projToSpecCoeff K n = sV)
    (e : (Scheme.Modules.pullback (π ≫ i)).obj (twistingSheaf (polyGrading K n) 1) ≅ L)
    (test : T ⟶ V) [IsClosedImmersion test] (d : IsZeroDimensionalOfDegree (test ≫ sV) 2)
    (bad : ¬ Function.Surjective (pullbackSectionTop test L)) :
    let P := AlgebraicGeometry.Proj (polyGrading K n)
    ∃ (p : Spec (.of K) ⟶ W) (a : Fin (n+1)),
      p ≫ i ≫ projToSpecCoeff K n = 𝟙 _ ∧ ⊤ ≤ p ⁻¹ᵁ subschemeChart i a ∧
        let z := i (p (IsLocalRing.closedPoint K))
        IsClosed ({z} : Set P) ∧ ∃ h : T ⟶ Spec (P.residueField z),
          test ≫ π ≫ i = h ≫ P.fromSpecResidueField z :=
  failedPolarizedTest_imagePointChart sV L π i overK e test d bad

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open MMP.Threefold.Bridges (hyperplaneSection)
attribute [local instance] MvPolynomial.gradedAlgebra

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {W : Scheme.{u}}
    [W.Over (Spec (.of K))] [IsVariety K (W ↘ Spec (.of K))] {n : ℕ}
    (h : W ⟶ AlgebraicGeometry.Proj (polyGrading K n))
    (overK : h ≫ Stacks.ProjectiveCohomology.projModelToSpec K n = W ↘ Spec (.of K))
    (image : topologicalKrullDim (closure (Set.range h)) = 3)
    (V : W.Opens) (meets : (V : Set W).Nonempty) :
    ∃ a b : Fin (n+1) → K, a ≠ 0 ∧ b ≠ 0 ∧
      let D := hyperplaneSection h a
      let C := hyperplaneSection (D.subschemeι ≫ h) b
      IsIntegral D.subscheme ∧ IsIntegral C.subscheme ∧
      ∃ z : C.subscheme, (C.subschemeι ≫ D.subschemeι) z ∈ V :=
  exists_integral_projected_pair_meeting_open h overK image V meets

end

section
section
open AlgebraicGeometry CategoryTheory FanoThreefolds FanoThreefolds.PanelE
open Stacks.ImmersionEvaluationSurjective (baseGerm)

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {T : Scheme.{u}}
    (q : T ⟶ Spec (.of K)) [IsProjectiveVariety K q] [Smooth q] (dimT : topologicalKrullDim T = 3)
    (M : T.Modules) [a : Stacks.Ample.IsInvertibleModule T M]
    (ident : M ≅ Stacks.SheafOfModules.dualSheaf T.presheaf T.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms q 3))
    (positive : Scheme.Modules.IsAmple T M)
    (prim : Function.Bijective (zmultiplesHom T.picardGroup (T.picardClass M a)))
    (z : T) (hz : IsClosed ({z} : Set T))
    (bz : ∀ sectionValue : Γ(M,⊤), z ∉ Stacks.Ample.nonvanishingLocus M sectionValue) :
    letI : Algebra K (T.presheaf.stalk z) := (baseGerm q z).toAlgebra
    Module.finrank K (LinearMap.range (globalPairJetLinear q M z (pairFrameAt M z))) ≤ 2 :=
  primitiveBasePoint_jetRank_le_two q dimT M ident positive prim z hz bz

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds FanoThreefolds.PanelE
open Stacks.ImmersionEvaluationSurjective (baseGerm)

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {T : Scheme.{u}}
    (q : T ⟶ Spec (.of K)) [IsProjectiveVariety K q] [Smooth q] (hd : topologicalKrullDim T = 3)
    (L : T.Modules) [a : Stacks.Ample.IsInvertibleModule T L]
    (w : L ≅ Stacks.SheafOfModules.dualSheaf T.presheaf T.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms q 3))
    (positive : Scheme.Modules.IsAmple T L) (prim : Function.Bijective (fun n : ℤ => n • T.picardClass L a))
    (p : T) (hc : IsClosed ({p} : Set T))
    (base : ∀ v : Γ(L,⊤), p ∉ Stacks.Ample.nonvanishingLocus L v)
    (rank : letI : Algebra K (T.presheaf.stalk p) := (baseGerm q p).toAlgebra
            2 ≤ Module.finrank K (LinearMap.range (globalPairJetLinear q L p (pairFrameAt L p)))) :
    ∃ y : T, y ⤳ p ∧ topologicalKrullDim (closure ({y} : Set T)) = 1 ∧
      ∀ v : Γ(L,⊤), y ∉ Stacks.Ample.nonvanishingLocus L v :=
  primitiveBasePoint_exists_baseCurve_of_jetRank q hd L w positive prim p hc base rank

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds FanoThreefolds.PanelE
open Stacks.ImmersionEvaluationSurjective (baseGerm)

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {T : Scheme.{u}}
    (q : T ⟶ Spec (.of K)) [IsProjectiveVariety K q] [Smooth q] (hd : topologicalKrullDim T = 3) :
    let A := Stacks.SheafOfModules.dualSheaf T.presheaf T.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms q 3)
    letI invA : Stacks.Ample.IsInvertibleModule T A := PanelG.threefoldAnticanonicalInvertible q hd
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple T A →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ q ⧸ MMP.Mori.OneCycle.numericallyTrivial q)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ b : T.picardGroup, T.picardClass A cls = m • b} 1 →
    ∀ z : T, IsClosed ({z} : Set T) →
      letI : Algebra K (T.presheaf.stalk z) := (baseGerm q z).toAlgebra
      (∃ t : Γ(A,⊤), z ∈ Stacks.Ample.nonvanishingLocus A t) ∨
        Module.finrank K (LinearMap.range (globalPairJetLinear q A z (pairFrameAt A z))) ≤ 2 :=
  anticanonical_nonvanishing_or_firstJetRank_le_two q hd

end

end

section
open AlgebraicGeometry CategoryTheory Opposite FanoThreefolds FanoThreefolds.PanelE
attribute [local instance] recognitionDivisorInvertible

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) [IsProjectiveVariety K p] [Smooth p] (d : topologicalKrullDim Y = 3) :
    let L := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms p 3)
    letI line : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible p d
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ c : Y.picardGroup, Y.picardClass L a = r • c} 1 →
    ∀ f : L.sections, f.eval (op ⊤) ≠ 0 →
    let S := @AlgebraicGeometry.zeroScheme Y L (@recognitionDivisorInvertible Y L line) (f.eval (op ⊤))
    let G := (Scheme.Modules.pullback S.subschemeι).obj L
    ∀ C : S.subscheme.IdealSheafData, Stacks.Divisors.IsEffectiveCartierDivisor C →
    ∀ v : Fin 3 → globalSectionsOverField K (S.subschemeι ≫ p) G, LinearIndependent K v →
    Submodule.span K (Set.range v) = LinearMap.ker (recognitionRestriction (S.subschemeι ≫ p) G C.subschemeι) →
    Stacks.SheafOfModules.tensorSectionsAt S.subscheme.sheaf.obj S.subscheme.ringCatSheaf.property
        (op ⊤) G G (v 0) (v 2) ≠
      Stacks.SheafOfModules.tensorSectionsAt S.subscheme.sheaf.obj S.subscheme.ringCatSheaf.property
        (op ⊤) G G (v 1) (v 1) :=
  anticanonicalMember_threeSectionKernel_no_conic p d

end

section
section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory FanoThreefolds FanoThreefolds.PanelE
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance checkPencilTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of k)) [IsProjectiveVariety k p] [Smooth p] (d : topologicalKrullDim V = 3) :
    let H := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms p 3)
    letI hi : Stacks.Ample.IsInvertibleModule V H := PanelG.threefoldAnticanonicalInvertible p d
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 hi
    Scheme.Modules.IsAmple V H →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ c : V.picardGroup, V.picardClass H a = n • c} 1 →
    ∀ (z : H.sections), z.eval (op ⊤) ≠ 0 →
    let S := @AlgebraicGeometry.zeroScheme V H (@recognitionDivisorInvertible V H hi) (z.eval (op ⊤))
    ∀ (E : S.subscheme.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor E]
      (h : S.subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)),
      h ≫ projToSpecCoeff k 1 = S.subschemeι ≫ p → IsIso h.c →
      ¬ Nonempty ((((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) (2 : ℤ))) ⊗
        Stacks.Divisors.modulesInvertibleSheaf E : S.subscheme.Modules) ≅ (Scheme.Modules.pullback S.subschemeι).obj H) :=
  anticanonicalMember_excludes_binaryPencil p d

end

section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory FanoThreefolds FanoThreefolds.PanelE
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance checkPencilPowersTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {V : Scheme.{u}}
    (p : V ⟶ Spec (.of k)) [IsProjectiveVariety k p] [Smooth p] (d : topologicalKrullDim V = 3) :
    let H := Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2 (Scheme.Hom.relativeDifferentialForms p 3)
    letI hi : Stacks.Ample.IsInvertibleModule V H := PanelG.threefoldAnticanonicalInvertible p d
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 hi
    Scheme.Modules.IsAmple V H →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ p ⧸ MMP.Mori.OneCycle.numericallyTrivial p)).toENat = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ c : V.picardGroup, V.picardClass H a = n • c} 1 →
    ∀ (z : H.sections), z.eval (op ⊤) ≠ 0 →
    let S := @AlgebraicGeometry.zeroScheme V H (@recognitionDivisorInvertible V H hi) (z.eval (op ⊤))
    ∀ (E : S.subscheme.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor E]
      (h : S.subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1)),
      h ≫ projToSpecCoeff k 1 = S.subschemeι ≫ p → IsIso h.c →
      ∀ g : ℕ, 2 ≤ g → ¬ Nonempty ((((Scheme.Modules.pullback h).obj (twistingSheaf (polyGrading k 1) (g : ℤ))) ⊗
        Stacks.Divisors.modulesInvertibleSheaf E : S.subscheme.Modules) ≅ (Scheme.Modules.pullback S.subschemeι).obj H) :=
  anticanonicalMember_excludes_pencilPower p d

end

end

section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges (systemSection)
attribute [local instance] globalSectionsModule

example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [IsProjectiveVariety K (Y ↘ Spec (.of K))] [Smooth (Y ↘ Spec (.of K))]
    (d : topologicalKrullDim Y = 3) (A : Y.Modules) [Stacks.Ample.IsInvertibleModule Y A]
    (hA : A ≅ Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms (Y ↘ Spec (.of K)) 3)) (amp : Scheme.Modules.IsAmple Y A)
    {n : ℕ} (s : Fin (n+1) → Γ(A,⊤)) (U : Y.Opens) (finiteSupport : ∀ q : Y, q ∉ U → IsClosed ({q} : Set Y)) :
    letI : U.toScheme.Over (Spec (.of K)) := ⟨U.ι ≫ Y ↘ Spec (.of K)⟩
    let M := (Scheme.Modules.pullback U.ι).obj A
    letI := isInvertible_pullbackObj U.ι A
    let v := fun i => pullbackGlobalSections U.ι A (s i)
    ∀ free : ⨆ c : Fin (n+1) → K, nonvanishingOpen U.toScheme M (systemSection v c) = ⊤,
      topologicalKrullDim (closure (Set.range (morphismOfGeneratingSections K (Fin (n+1) → K)
          M (systemSection v) free))) = 3 →
      ∀ (q : Y) (m : TopCat.Presheaf.stalk (C := Ab.{u}) A.presheaf q),
        ∃ (T : Finset (Γ(A,⊤))) (b : Γ(A,⊤) → Y.presheaf.stalk q),
          m = ∑ t ∈ T, b t • (A.presheaf.Γgerm q).hom t :=
  anticanonicalGeneration_of_threeDimensional_free_locus d A hA amp s U finiteSupport

end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace FanoThreefolds.PanelE
open Stacks.ProjectiveChart (subschemeChart)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges (systemSection)
attribute [local instance] globalSectionsModule MvPolynomial.gradedAlgebra

example {K : Type u} [Field K] [IsAlgClosed K] {V W T : Scheme.{u}}
    [IsIntegral V] [IsIntegral W] [IsIntegral T] [T.Over (Spec (.of K))]
    {a d : ℕ} (incl : W ⟶ AlgebraicGeometry.Proj (polyGrading K (a+1))) [IsClosedImmersion incl]
    (nd : Function.Injective (pullbackSectionTop incl (twistingSheaf (polyGrading K (a+1)) 1)))
    (π : V ⟶ W) [IsDominant π] [IsFinite π] [Smooth (π ≫ incl ≫ projToSpecCoeff K (a+1))]
    (bir : letI := (dominantFunctionFieldMap π).toAlgebra
           Module.finrank W.functionField V.functionField = 1)
    (dimV : topologicalKrullDim V = (d : WithBot ℕ∞)) (ambient : d < a+1)
    (h : T ⟶ W) [IsDominant h] (tri : h ≫ incl ≫ projToSpecCoeff K (a+1) = T ↘ Spec (.of K))
    (mark : Spec (.of K) ⟶ W) (rational : mark ≫ incl ≫ projToSpecCoeff K (a+1) = 𝟙 _)
    (pivot : Fin (a+1+1)) (inside : ⊤ ≤ mark ⁻¹ᵁ subschemeChart incl pivot)
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L]
    (iso : (Scheme.Modules.pullback (h ≫ incl)).obj (twistingSheaf (polyGrading K (a+1)) 1) ≅ L) :
    let c := imageCoordinateValues incl pivot mark inside
    let v := fun i => iso.hom.app ⊤ (centeredHyperplaneSections (h ≫ incl) pivot c i)
    ∀ gen : ⨆ l : Fin (a+1) → K, nonvanishingOpen T L (systemSection v l) = ⊤,
      topologicalKrullDim V ≤ topologicalKrullDim (closure (Set.range
        (morphismOfGeneratingSections K (Fin (a+1) → K) L (systemSection v) gen))) :=
  centeredSystem_imageDimension_ge_source incl nd π bir dimV ambient h tri mark rational pivot inside L iso

end

section
section
open AlgebraicGeometry CategoryTheory FanoThreefolds.PanelE
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

/-- The test may be nonreduced. Its degree is computed on the supplied closed
subscheme of the original variety. The target of the finite map may be singular. -/
example {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {V W : Scheme.{u}}
    [V.Over (Spec (.of K))] [IsProjectiveVariety K (V ↘ Spec (.of K))]
    [Smooth (V ↘ Spec (.of K))] [IsIntegral W] (dimV : topologicalKrullDim V = 3)
    (A : V.Modules) [Stacks.Ample.IsInvertibleModule V A]
    (omega : A ≅ Stacks.SheafOfModules.dualSheaf V.presheaf V.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms (V ↘ Spec (.of K)) 3)) (ample : Scheme.Modules.IsAmple V A)
    (π : V ⟶ W) [IsFinite π] [IsDominant π]
    (bir : letI := (dominantFunctionFieldMap π).toAlgebra
           Module.finrank W.functionField V.functionField = 1)
    {a : ℕ} (incl : W ⟶ AlgebraicGeometry.Proj (polyGrading K (a+1))) [IsClosedImmersion incl]
    (nd : Function.Injective (pullbackSectionTop incl (twistingSheaf (polyGrading K (a+1)) 1)))
    (ambient : 3 < a+1) (O : W.Opens) (dense : Dense (O : Set W)) (iso : IsIso (π ∣_ O))
    (overField : (π ≫ incl) ≫ projToSpecCoeff K (a+1) = V ↘ Spec (.of K))
    (polarization : (Scheme.Modules.pullback (π ≫ incl)).obj
        (twistingSheaf (polyGrading K (a+1)) 1) ≅ A)
    {T : Scheme.{u}} (test : T ⟶ V) [IsClosedImmersion test]
    (lengthTwo : IsZeroDimensionalOfDegree (test ≫ V ↘ Spec (.of K)) 2) :
    ∀ z : Γ((Scheme.Modules.pullback test).obj A, ⊤),
      ∃ a : Γ(A,⊤), pullbackSectionTop test A a = z :=
  markedFiniteDegreeOne_separates dimV A omega ample π bir incl nd ambient O dense iso
    overField polarization test lengthTwo

end

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
namespace FanoThreefolds.PanelE.Audit
attribute [local instance] MvPolynomial.gradedAlgebra

example : ExpandedGeneration.{u} → ExpandedMap.{u} := anticanonicalMap_of_globalGeneration.{u}

example :
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (hd : topologicalKrullDim Y = 3),
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3)
    letI line : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible f hd
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ f ⧸ MMP.Mori.OneCycle.numericallyTrivial f)).toENat = 1 →
    IsGreatest {m : ℤ | 0 < m ∧ ∃ c : Y.picardGroup, Y.picardClass L a = m • c} 1 →
    (∀ (x : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf x),
      ∃ (T : Finset (Γ(L, ⊤))) (c : Γ(L, ⊤) → Y.presheaf.stalk x),
        v = ∑ t ∈ T, c t • (L.presheaf.Γgerm x).hom t) →
    ∃ (N : ℕ) (φ : Y ⟶ AlgebraicGeometry.Proj (polyGrading K N)),
      Module.finrank K (globalSectionsOverField K f L) = N + 1 ∧ IsFinite φ ∧
      φ ≫ projToSpecCoeff K N = f ∧
      Nonempty ((Scheme.Modules.pullback φ).obj (twistingSheaf (polyGrading K N) 1) ≅ L) ∧
      Function.Bijective (pullbackSectionTop φ (twistingSheaf (polyGrading K N) 1)) ∧
      (IsClosedImmersion φ ∨
        ∃ (_ : IsIntegral Y) (_ : IsIntegral φ.ker.subscheme) (π : Y ⟶ φ.ker.subscheme)
          (_ : IsFinite π) (_ : IsDominant π), π ≫ φ.ker.subschemeι = φ ∧
            Function.Surjective π ∧
            (letI := (dominantFunctionFieldMap π).toAlgebra
             Module.finrank φ.ker.subscheme.functionField Y.functionField) = 2) := fun _ _ _ _ _ p _ _ d => anticanonicalMap_of_generatesStalks p d

end FanoThreefolds.PanelE.Audit

end

end

#check FanoThreefolds.PanelG.linearKernelBounds_proved
#check FanoThreefolds.PanelG.linearFiniteAvoidance_proved
#check FanoThreefolds.PanelG.linearRelativeAvoidance_proved
#check FanoThreefolds.PanelG.linearSimultaneousKernels_proved
#check FanoThreefolds.PanelG.linearKernelVector_avoiding_of_rankTests
#check FanoThreefolds.PanelG.linearAvoidanceStatement_proved
#check FanoThreefolds.PanelG.RegularCut.cartierCanonical
#check FanoThreefolds.PanelG.RegularCut.projectiveCompleteIntersection_proved
#check FanoThreefolds.PanelG.RegularCut.regularCutInterface_proved
#check FanoThreefolds.PanelG.RegularCut.completeIntersectionThreefold
#check FanoThreefolds.PanelE.regularPair_square_colon
#check FanoThreefolds.PanelE.nestedCartier_square_colon_at_surface
#check FanoThreefolds.PanelE.nestedCartier_square_colon_at_point
#check FanoThreefolds.PanelE.failedPolarizedTest_imagePointChart
#check FanoThreefolds.PanelE.exists_projected_integral_hyperplane
#check FanoThreefolds.PanelE.projected_image_hyperplaneSection
#check FanoThreefolds.PanelE.exists_proper_integral_projected_pair_meeting_open
#check FanoThreefolds.PanelE.exists_integral_projected_pair_meeting_open
#check FanoThreefolds.PanelE.exists_projected_point_coordinates
#check FanoThreefolds.PanelE.projected_vanishes_on_residue_point
#check FanoThreefolds.PanelE.exists_projected_coordinates_of_map
#check FanoThreefolds.PanelE.idealMapsExtend_of_fixedDivisorSheaf
#check FanoThreefolds.PanelE.canonicalBase_exists_pole
#check FanoThreefolds.PanelE.residualBaseAt_of_pole
#check FanoThreefolds.PanelE.zeroSchemeTensor_productIdeals
#check FanoThreefolds.PanelE.fixedBasePoint_allPowers_of_pole
#check FanoThreefolds.PanelE.canonicalBase_le_pointIdealSquare
#check FanoThreefolds.PanelE.canonicalBase_stalk_eq_bot
#check FanoThreefolds.PanelE.primitiveRegularPair_basepoint
#check FanoThreefolds.PanelE.primitiveRegularPair_fixedStalk
#check FanoThreefolds.PanelE.simpleBasePairIdeal
#check FanoThreefolds.PanelE.primitiveBasePoint_noThreeIndependentJets
#check FanoThreefolds.PanelE.primitiveBasePoint_jetRank_le_two
#check FanoThreefolds.PanelE.idealStalk_generization
#check FanoThreefolds.PanelE.primitiveBasePoint_exists_baseCurve_of_pairJets
#check FanoThreefolds.PanelE.primitiveBasePoint_exists_baseCurve_of_jetRank
#check FanoThreefolds.PanelE.primitiveBasePoint_jetRank_le_one_of_closedBase
#check FanoThreefolds.PanelE.anticanonical_nonvanishing_or_firstJetRank_le_two
#check FanoThreefolds.PanelE.centeredImageCoords_generate
#check FanoThreefolds.PanelE.imageLinearForm_on_standardChart
#check FanoThreefolds.PanelE.centeredImageCoords_independent
#check FanoThreefolds.PanelE.centeredImageCoords_atPoint
#check FanoThreefolds.PanelE.rationalPoint_centeredChartCoordinates
#check FanoThreefolds.PanelE.nestedCartier_le_of_mul_le_square
#check FanoThreefolds.PanelE.conicRelation_exists_quotient_vanishing
#check FanoThreefolds.PanelE.anticanonicalFourSections_no_conic_relation
#check FanoThreefolds.PanelE.lift_restrictionKernel_basis
#check FanoThreefolds.PanelE.anticanonicalMember_threeSectionKernel_no_conic
#check FanoThreefolds.PanelE.binaryQuadrics_tensor_basis
#check FanoThreefolds.PanelE.binaryQuadrics_of_connected_pencil
#check FanoThreefolds.PanelE.cartier_connected_binary_pencil
#check FanoThreefolds.PanelE.cartier_negativeTwist_binary_pencil
#check FanoThreefolds.PanelE.anticanonicalMember_excludes_binaryPencil
#check FanoThreefolds.PanelE.pencilCoordinateDivisor_cartier_and_line
#check FanoThreefolds.PanelE.pencilPower_binary_cartier
#check FanoThreefolds.PanelE.anticanonicalMember_excludes_pencilPower
#check FanoThreefolds.PanelE.exists_original_integral_projected_pair
#check FanoThreefolds.PanelE.projected_cut_presentation_of_coordinates
#check FanoThreefolds.PanelE.projected_sections_vanish_on_subscheme
#check FanoThreefolds.PanelE.projected_pair_contains_subscheme
#check FanoThreefolds.PanelE.projected_pair_dimension_one
#check FanoThreefolds.PanelE.projectedGeneratedMap_over
#check FanoThreefolds.PanelE.projectedGeneratedMap_imageDimension
#check FanoThreefolds.PanelE.projectedGeneratedMap_coordinates
#check FanoThreefolds.PanelE.projectedGeneratedTuple_coordinates
#check FanoThreefolds.PanelE.exists_integral_original_pair_through_test
#check FanoThreefolds.PanelE.exists_polarized_subsystem_through_finite_fiber
#check FanoThreefolds.PanelE.anticanonicalGeneration_of_threeDimensional_free_locus
#check FanoThreefolds.PanelE.anticanonical_separates_of_projected_dimension
#check FanoThreefolds.PanelE.centeredHyperplane_val
#check FanoThreefolds.PanelE.centeredHyperplane_chartPresentation
#check FanoThreefolds.PanelE.centeredHyperplanes_cut_point
#check FanoThreefolds.PanelE.centeredHyperplane_vanish_atPoint
#check FanoThreefolds.PanelE.centeredHyperplanes_fibre
#check FanoThreefolds.PanelE.projected_polynomial_ratios_trdeg_le_image
#check FanoThreefolds.PanelE.projected_tuple_ratios_trdeg_le_image
#check FanoThreefolds.PanelE.projected_germ_ratio_in_frame
#check FanoThreefolds.PanelE.projected_affine_directions_trdeg_le_image
#check FanoThreefolds.PanelE.centeredHyperplaneSections_pulled_frame
#check FanoThreefolds.PanelE.centeredHyperplaneSections_generic_ratio
#check FanoThreefolds.PanelE.centeredSystem_imageDimension_ge_source
#check FanoThreefolds.PanelE.markedFiniteDegreeOne_separates
#check FanoThreefolds.PanelE.finiteDegreeOne_dense_iso_open
#check FanoThreefolds.PanelE.completeMap_closed_of_degreeTwo_separation
#check FanoThreefolds.PanelE.fourSection_image_degree
#check FanoThreefolds.PanelE.anticanonicalMap_of_generatesStalks
#check FanoThreefolds.PanelE.anticanonicalMap_of_globalGeneration

#print axioms FanoThreefolds.PanelG.linearKernelBounds_proved
#print axioms FanoThreefolds.PanelG.linearFiniteAvoidance_proved
#print axioms FanoThreefolds.PanelG.linearRelativeAvoidance_proved
#print axioms FanoThreefolds.PanelG.linearSimultaneousKernels_proved
#print axioms FanoThreefolds.PanelG.linearKernelVector_avoiding_of_rankTests
#print axioms FanoThreefolds.PanelG.linearAvoidanceStatement_proved
#print axioms FanoThreefolds.PanelG.RegularCut.cartierCanonical
#print axioms FanoThreefolds.PanelG.RegularCut.projectiveCompleteIntersection_proved
#print axioms FanoThreefolds.PanelG.RegularCut.regularCutInterface_proved
#print axioms FanoThreefolds.PanelG.RegularCut.completeIntersectionThreefold
#print axioms FanoThreefolds.PanelE.GeneralAnticanonicalStatement
#print axioms FanoThreefolds.PanelE.Audit.ExpandedGeneralAnticanonical
#print axioms FanoThreefolds.PanelE.regularPair_square_colon
#print axioms FanoThreefolds.PanelE.nestedCartier_square_colon_at_surface
#print axioms FanoThreefolds.PanelE.nestedCartier_square_colon_at_point
#print axioms FanoThreefolds.PanelE.failedPolarizedTest_imagePointChart
#print axioms FanoThreefolds.PanelE.exists_projected_integral_hyperplane
#print axioms FanoThreefolds.PanelE.projected_image_hyperplaneSection
#print axioms FanoThreefolds.PanelE.exists_proper_integral_projected_pair_meeting_open
#print axioms FanoThreefolds.PanelE.exists_integral_projected_pair_meeting_open
#print axioms FanoThreefolds.PanelE.exists_projected_point_coordinates
#print axioms FanoThreefolds.PanelE.projected_vanishes_on_residue_point
#print axioms FanoThreefolds.PanelE.exists_projected_coordinates_of_map
#print axioms FanoThreefolds.PanelE.idealMapsExtend_of_fixedDivisorSheaf
#print axioms FanoThreefolds.PanelE.canonicalBase_exists_pole
#print axioms FanoThreefolds.PanelE.residualBaseAt_of_pole
#print axioms FanoThreefolds.PanelE.zeroSchemeTensor_productIdeals
#print axioms FanoThreefolds.PanelE.fixedBasePoint_allPowers_of_pole
#print axioms FanoThreefolds.PanelE.canonicalBase_le_pointIdealSquare
#print axioms FanoThreefolds.PanelE.canonicalBase_stalk_eq_bot
#print axioms FanoThreefolds.PanelE.primitiveRegularPair_basepoint
#print axioms FanoThreefolds.PanelE.primitiveRegularPair_fixedStalk
#print axioms FanoThreefolds.PanelE.simpleBasePairIdeal
#print axioms FanoThreefolds.PanelE.primitiveBasePoint_noThreeIndependentJets
#print axioms FanoThreefolds.PanelE.primitiveBasePoint_jetRank_le_two
#print axioms FanoThreefolds.PanelE.idealStalk_generization
#print axioms FanoThreefolds.PanelE.primitiveBasePoint_exists_baseCurve_of_pairJets
#print axioms FanoThreefolds.PanelE.primitiveBasePoint_exists_baseCurve_of_jetRank
#print axioms FanoThreefolds.PanelE.primitiveBasePoint_jetRank_le_one_of_closedBase
#print axioms FanoThreefolds.PanelE.anticanonical_nonvanishing_or_firstJetRank_le_two
#print axioms FanoThreefolds.PanelE.centeredImageCoords
#print axioms FanoThreefolds.PanelE.imageCoordinateValues
#print axioms FanoThreefolds.PanelE.centeredImageCoords_generate
#print axioms FanoThreefolds.PanelE.imageLinearForm_on_standardChart
#print axioms FanoThreefolds.PanelE.centeredImageCoords_independent
#print axioms FanoThreefolds.PanelE.centeredImageCoords_atPoint
#print axioms FanoThreefolds.PanelE.rationalPoint_centeredChartCoordinates
#print axioms FanoThreefolds.PanelE.nestedCartier_le_of_mul_le_square
#print axioms FanoThreefolds.PanelE.conicRelation_exists_quotient_vanishing
#print axioms FanoThreefolds.PanelE.anticanonicalFourSections_no_conic_relation
#print axioms FanoThreefolds.PanelE.lift_restrictionKernel_basis
#print axioms FanoThreefolds.PanelE.anticanonicalMember_threeSectionKernel_no_conic
#print axioms FanoThreefolds.PanelE.binaryQuadrics_tensor_basis
#print axioms FanoThreefolds.PanelE.binaryQuadrics_of_connected_pencil
#print axioms FanoThreefolds.PanelE.cartier_connected_binary_pencil
#print axioms FanoThreefolds.PanelE.cartier_negativeTwist_binary_pencil
#print axioms FanoThreefolds.PanelE.anticanonicalMember_excludes_binaryPencil
#print axioms FanoThreefolds.PanelE.pencilCoordinateDivisor
#print axioms FanoThreefolds.PanelE.pencilCoordinateDivisor_cartier_and_line
#print axioms FanoThreefolds.PanelE.pencilPower_binary_cartier
#print axioms FanoThreefolds.PanelE.anticanonicalMember_excludes_pencilPower
#print axioms FanoThreefolds.PanelE.exists_original_integral_projected_pair
#print axioms FanoThreefolds.PanelE.projected_cut_presentation_of_coordinates
#print axioms FanoThreefolds.PanelE.projected_sections_vanish_on_subscheme
#print axioms FanoThreefolds.PanelE.projected_pair_contains_subscheme
#print axioms FanoThreefolds.PanelE.projected_pair_dimension_one
#print axioms FanoThreefolds.PanelE.projectedGeneratedMap
#print axioms FanoThreefolds.PanelE.projectedGeneratedMap_over
#print axioms FanoThreefolds.PanelE.projectedGeneratedMap_imageDimension
#print axioms FanoThreefolds.PanelE.projectedGeneratedMap_coordinates
#print axioms FanoThreefolds.PanelE.projectedGeneratedTuple_coordinates
#print axioms FanoThreefolds.PanelE.exists_integral_original_pair_through_test
#print axioms FanoThreefolds.PanelE.exists_polarized_subsystem_through_finite_fiber
#print axioms FanoThreefolds.PanelE.anticanonicalGeneration_of_threeDimensional_free_locus
#print axioms FanoThreefolds.PanelE.anticanonical_separates_of_projected_dimension
#print axioms FanoThreefolds.PanelE.centeredHyperplane
#print axioms FanoThreefolds.PanelE.centeredHyperplane_val
#print axioms FanoThreefolds.PanelE.centeredHyperplaneSections
#print axioms FanoThreefolds.PanelE.centeredHyperplane_chartPresentation
#print axioms FanoThreefolds.PanelE.centeredHyperplanes_cut_point
#print axioms FanoThreefolds.PanelE.centeredHyperplane_vanish_atPoint
#print axioms FanoThreefolds.PanelE.centeredHyperplanes_fibre
#print axioms FanoThreefolds.PanelE.projected_polynomial_ratios_trdeg_le_image
#print axioms FanoThreefolds.PanelE.projected_tuple_ratios_trdeg_le_image
#print axioms FanoThreefolds.PanelE.projected_germ_ratio_in_frame
#print axioms FanoThreefolds.PanelE.projected_affine_directions_trdeg_le_image
#print axioms FanoThreefolds.PanelE.centeredHyperplaneSections_pulled_frame
#print axioms FanoThreefolds.PanelE.centeredHyperplaneSections_generic_ratio
#print axioms FanoThreefolds.PanelE.centeredSystem_imageDimension_ge_source
#print axioms FanoThreefolds.PanelE.markedFiniteDegreeOne_separates
#print axioms FanoThreefolds.PanelE.finiteDegreeOne_dense_iso_open
#print axioms FanoThreefolds.PanelE.completeMap_closed_of_degreeTwo_separation
#print axioms FanoThreefolds.PanelE.fourSection_image_degree
#print axioms FanoThreefolds.PanelE.anticanonicalMap_of_generatesStalks
#print axioms FanoThreefolds.PanelE.anticanonicalMap_of_globalGeneration
