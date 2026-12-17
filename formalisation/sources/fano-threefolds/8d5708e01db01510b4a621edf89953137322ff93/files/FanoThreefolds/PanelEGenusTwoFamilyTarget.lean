import FanoThreefolds.PanelEGenusTwoSexticTarget
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.UniversalForms

section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.Audit

attribute [local instance] sexticLineInvertible doubleSolidTwistInvertible MvPolynomial.gradedAlgebra

noncomputable abbrev sexticEquationIdeal {K : Type u} [Field K] (q : polyGrading K 3 6) :=
  zeroScheme (AlgebraicGeometry.Proj (polyGrading K 3)) (twistingSheaf (polyGrading K 3) 6)
    (degreeSection (polyGrading K 3) 6 q)

def ExpandedSexticAlgebra {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 3)) (q : polyGrading K 3 6) : Prop :=
  let P := AlgebraicGeometry.Proj (polyGrading K 3)
  let N : P.Modules := twistingSheaf (polyGrading K 3) (-3)
  ∃ i : N ⟶ (Scheme.Modules.pushforward f).obj (_root_.SheafOfModules.unit Y.ringCatSheaf),
    (∀ U : P.Opens, Function.Bijective (fun a : Γ(P, U) × Γ(N, U) =>
      f.app U a.1 + doubleCoverSectionFunction f i U a.2)) ∧
    ∀ (U : P.Opens) (x y : Γ(N, U)), doubleCoverSectionFunction f i U x *
      doubleCoverSectionFunction f i U y = f.app U (sexticOddProduct q U x y)

set_option maxRecDepth 8000 in
def ExpandedGenusTwoRecognition : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (g : Y ⟶ Spec (.of K)) [IsProjectiveVariety K g] [Smooth g] (d : topologicalKrullDim Y = 3),
    let L : Y.Modules := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms g 3)
    letI inv : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible g d
    let c := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 inv
    Scheme.Modules.IsAmple Y L →
    (Module.rank ℝ (MMP.Mori.OneCycle ℝ g ⧸ MMP.Mori.OneCycle.numericallyTrivial g)).toENat = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ M : Y.picardGroup, Y.picardClass L c = r • M} 1 →
    intersectionNumber K g (𝟙 Y) 3 d.le (fun _ : Fin 3 => L) = 2 →
    Module.finrank K (globalSectionsOverField K g L) = 4 ∧
    (∀ (y : Y) (v : TopCat.Presheaf.stalk (C := Ab.{u}) L.presheaf y),
      ∃ (S : Finset (Γ(L, ⊤))) (a : Γ(L, ⊤) → Y.presheaf.stalk y),
        v = ∑ t ∈ S, a t • (L.presheaf.Γgerm y).hom t) ∧
    ∃ f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 3),
      (f ≫ projToSpecCoeff K 3 = g ∧
        Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 3) 1) ≅ L) ∧
        Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading K 3) 1)) ∧
        IsFinite f ∧ Flat f ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2) ∧
      ∃ q : polyGrading K 3 6, (q : MvPolynomial (Fin 4) K) ≠ 0 ∧
        Smooth ((sexticEquationIdeal q).subschemeι ≫ projToSpecCoeff K 3) ∧
        MMP.Mori.zeroSchemeIdeal (doubleSolidTwist K (-3)) 2 (sexticPairing q) = sexticEquationIdeal q ∧
        ExpandedSexticAlgebra f q ∧
        ∃ e : Y ≅ MMP.Mori.cyclicCover (doubleSolidTwist K (-3)) 2 (sexticPairing q),
          e.hom ≫ MMP.Mori.cyclicCoverToBase (doubleSolidTwist K (-3)) 2 (sexticPairing q) = f

def ExpandedSexticInvariants {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ AlgebraicGeometry.Proj (polyGrading K 3)) : Prop :=
  let g := f ≫ projToSpecCoeff K 3
  let L := (Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 3) 1)
  let w := Scheme.Hom.relativeDifferentialForms g 3
  let A := Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2 w
  IsProjectiveVariety K g ∧ Smooth g ∧ IsIntegral Y ∧
    ∃ (d : topologicalKrullDim Y = 3) (_ : IsProper g) (_ : Stacks.Ample.IsInvertibleModule Y L)
      (_ : Stacks.Ample.IsInvertibleModule Y w) (inv : Stacks.Ample.IsInvertibleModule Y A),
      Nonempty (w ≅ (Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading K 3) (-1))) ∧
      Nonempty (A ≅ L) ∧ Scheme.Modules.IsAmple Y L ∧ Scheme.Modules.IsAmple Y A ∧
      intersectionNumber K g (𝟙 Y) 3 d.le (fun _ : Fin 3 => L) = 2 ∧
      intersectionNumber K g (𝟙 Y) 3 d.le (fun _ : Fin 3 => A) = 2 ∧
      ∃ line : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L,
        Function.Bijective (fun m : ℤ => m • Y.picardClass L line) ∧
        (Module.rank ℝ (MMP.Mori.OneCycle ℝ g ⧸ MMP.Mori.OneCycle.numericallyTrivial g)).toENat = 1 ∧
        IsGreatest {n : ℤ | 0 < n ∧ ∃ M : Y.picardGroup,
          Y.picardClass A ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv) = n • M} 1

def ExpandedGenusTwoConstruction : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (q : polyGrading K 3 6),
    (q : MvPolynomial (Fin 4) K) ≠ 0 →
    Smooth ((sexticEquationIdeal q).subschemeι ≫ projToSpecCoeff K 3) →
    let f := MMP.Mori.cyclicCoverToBase (doubleSolidTwist K (-3)) 2 (sexticPairing q)
    IsFinite f ∧ Flat f ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2 ∧
    MMP.Mori.zeroSchemeIdeal (doubleSolidTwist K (-3)) 2 (sexticPairing q) = sexticEquationIdeal q ∧
    ExpandedSexticAlgebra f q ∧ ExpandedSexticInvariants f

set_option maxRecDepth 8000 in
example : GenusTwoRecognitionStatement.{u} = ExpandedGenusTwoRecognition.{u} := rfl
example : GenusTwoConstructionStatement.{u} = ExpandedGenusTwoConstruction.{u} := rfl

end FanoThreefolds.PanelE.Audit
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE
namespace SexticParameters

/-- The exponents of all degree-six monomials in the four projective coordinates. -/
abbrev Index := ↥(Stacks.UniversalForms.Exponents 3 6)

abbrev CoefficientRing (k : Type u) [CommRing k] := MvPolynomial Index k
noncomputable abbrev ParameterSpace (k : Type u) [CommRing k] : Scheme.{u} :=
  Spec (.of (CoefficientRing k))

/-- The literal coefficient-specialization map.  The form retains its scale. -/
noncomputable def parameterMap (k : Type u) [Field k]
    {K : Type u} [Field K] [Algebra k K] (F : polyGrading K 3 6) :
    Spec (.of K) ⟶ ParameterSpace k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K)
    (fun e : Index => F.val.coeff e.val)))

noncomputable def fermat (k : Type u) [Field k] : polyGrading k 3 6 :=
  ⟨∑ i : Fin 4, MvPolynomial.X i ^ 6, (mem_homogeneousSubmodule _ _).2
    (IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X k i).pow 6)⟩

end SexticParameters

/-- The exact smooth-branch open in affine sextic coefficient space, its original-field
Fermat point, and the actual polarized double solid at every smooth geometric equation. -/
def GenusTwoExistenceStatement : Prop :=
  Fintype.card SexticParameters.Index = 84 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (SexticParameters.ParameterSpace k).Opens,
      SexticParameters.parameterMap k (SexticParameters.fermat k)
        (IsLocalRing.closedPoint k) ∈ U ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (F : polyGrading K 3 6),
        (SexticParameters.parameterMap k F (IsLocalRing.closedPoint K) ∈ U ↔
          F.val ≠ 0 ∧ IsSmoothSexticBranch F) ∧
        (∀ [IsAlgClosed K], SexticParameters.parameterMap k F (IsLocalRing.closedPoint K) ∈ U →
          SexticDoubleSolidConclusion (sexticDoubleProjection F))

/-- The coefficient point is independently written out as the map from polynomial
evaluation, and the field model is the cyclic cover of the specialized equation. -/
def ExpandedGenusTwoExistence : Prop :=
  Fintype.card ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 4)) 6) = 84 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (Spec (.of (MvPolynomial ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 4)) 6) k))).Opens,
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k k)
        (fun e : SexticParameters.Index =>
          (∑ i : Fin 4, MvPolynomial.X i ^ 6 : MvPolynomial (Fin 4) k).coeff e.val))))
        (IsLocalRing.closedPoint k) ∈ U ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (G : polyGrading K 3 6),
        let q : Spec (.of K) ⟶ SexticParameters.ParameterSpace k :=
          Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K)
            (fun e : SexticParameters.Index => (G : MvPolynomial (Fin 4) K).coeff e.val)))
        (q (IsLocalRing.closedPoint K) ∈ U ↔
          (G : MvPolynomial (Fin 4) K) ≠ 0 ∧
            Smooth ((Audit.sexticEquationIdeal G).subschemeι ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K 3)) ∧
        (∀ [IsAlgClosed K], q (IsLocalRing.closedPoint K) ∈ U →
          Audit.ExpandedSexticInvariants (sexticDoubleProjection G))

set_option maxRecDepth 8000 in
example : GenusTwoExistenceStatement.{u} = ExpandedGenusTwoExistence.{u} := rfl

end FanoThreefolds.PanelE
end
