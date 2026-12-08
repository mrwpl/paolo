import FanoThreefolds.DoubleSolidProposal
import StacksFrontier.AlgebraicGeometry.HomogeneousQuotient.Basic
import StacksFrontier.RingTheory.GradedAlgebra.WeightedPresentation
import Mathlib.AlgebraicGeometry.Fiber
import FanoThreefolds.QuadricsNumerics
import FanoThreefolds.CubicNumericalPicard
import FanoThreefolds.CubicIndex
import FanoThreefolds.CubicProposal
import FanoThreefolds.RecognitionSectionsMember
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.LocallyNoetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.Chart
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjMapTwistDegreeSection.Basic
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import StacksFrontier.AlgebraicGeometry.ProjTwistQuotient.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.UniversalForms
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceNoetherian.Basic
import FanoThreefolds.CubicInvariantsProposal
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.MapDomain

section
/-! Weighted sextic models in five variables, with their actual quotient Proj over the given field. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Opposite
open Stacks.RingTheory.HomogeneousQuotient
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open scoped BigOperators

universe u

namespace FanoThreefolds.PanelB.DegreeOne

noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

@[instance_reducible] local instance targetMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

def sexticWeights : Fin 5 → ℕ := ![1, 1, 1, 2, 3]

/-- A literal polynomial in five weighted variables, not an opaque model predicate. -/
structure SexticEquation (R : Type u) [CommRing R] where
  polynomial : MvPolynomial (Fin 5) R
  homogeneous : polynomial.IsWeightedHomogeneous sexticWeights 6

namespace SexticEquation

variable {R : Type u} [CommRing R]

def ideal (F : SexticEquation R) :
    HomogeneousIdeal (weightedHomogeneousSubmodule R sexticWeights) :=
  ⟨Ideal.span {F.polynomial}, Ideal.homogeneous_span _ _ (by
    rintro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨6, F.homogeneous⟩)⟩

abbrev coordinateRing (F : SexticEquation R) := MvPolynomial (Fin 5) R ⧸ F.ideal.toIdeal
abbrev grading (F : SexticEquation R) :=
  quotientGrading (weightedHomogeneousSubmodule R sexticWeights) F.ideal
abbrev model (F : SexticEquation R) : Scheme.{u} := AlgebraicGeometry.Proj F.grading

def toSpec (F : SexticEquation R) : F.model ⟶ Spec (.of R) :=
  Proj.toSpecZero F.grading ≫ Spec.map (CommRingCat.ofHom (algebraMap R (F.grading 0)))

abbrev twist (F : SexticEquation R) (n : ℤ) : F.model.Modules := twistingSheaf F.grading n

def map (F : SexticEquation R) {S : Type u} [CommRing S] (φ : R →+* S) : SexticEquation S :=
  ⟨MvPolynomial.map φ F.polynomial, by
    intro d hd
    apply F.homogeneous
    intro hz
    exact hd (by rw [MvPolynomial.coeff_map, hz, map_zero])⟩

end SexticEquation

/-- The two coefficients exclude the two singular coordinate points of P(1,1,1,2,3).
No invertibility, Picard, degree or canonical conclusion is included as a hypothesis. -/
def SexticAdmissible {k : Type u} [Field k] (F : SexticEquation k) : Prop :=
  F.polynomial.coeff (Finsupp.single (3 : Fin 5) 3) ≠ 0 ∧
  F.polynomial.coeff (Finsupp.single (4 : Fin 5) 2) ≠ 0 ∧ Smooth F.toSpec

/-- Isomorphism of the actual original polarized scheme over its original coefficient field. -/
def HasPolarizedWeightedSextic {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (H : X.Modules) : Prop :=
  ∃ F : SexticEquation k, SexticAdmissible F ∧
    ∃ e : X ≅ F.model, e.hom ≫ F.toSpec = s ∧
      Nonempty ((Scheme.Modules.pullback e.hom).obj (F.twist 1) ≅ H)

/-- Recognition for the supplied primitive integral Picard generator. -/
def IntrinsicDegreeOneRecognitionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
    Scheme.Modules.IsAmple X H →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 →
    Module.finrank k (globalSectionsOverField k s H) = 3 ∧ HasPolarizedWeightedSextic s H

/-- Expanded over-field presentation used for the independent intrinsic check. -/
def ExpandedIntrinsicDegreeOneRecognition : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
    Scheme.Modules.IsAmple X H →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    Nonempty (sheafDual (Scheme.Hom.relativeDifferentialForms s 3) ≅ H ⊗ H) →
    selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 →
    Module.finrank k (globalSectionsOverField k s H) = 3 ∧
      ∃ F : SexticEquation k,
        (F.polynomial.coeff (Finsupp.single (3 : Fin 5) 3) ≠ 0 ∧
          F.polynomial.coeff (Finsupp.single (4 : Fin 5) 2) ≠ 0 ∧ Smooth F.toSpec) ∧
        ∃ e : X ≅ F.model, e.hom ≫ F.toSpec = s ∧
          Nonempty ((Scheme.Modules.pullback e.hom).obj (twistingSheaf F.grading 1) ≅ H)

/-- Every invariant is computed on the supplied weighted hypersurface itself.
The canonical bundle is wedge³ of its actual relative differentials. -/
def WeightedSexticConclusion {k : Type u} [Field k] (F : SexticEquation k) : Prop :=
  let X := F.model
  let s := F.toSpec
  let H := F.twist 1
  let w := Scheme.Hom.relativeDifferentialForms s 3
  let A := sheafDual w
  IsProjectiveVariety k s ∧ Smooth s ∧ IsIntegral X ∧
    ∃ (hd : topologicalKrullDim X = 3) (_hp : IsProper s)
      (_hH : Stacks.Ample.IsInvertibleModule X H) (_hw : Stacks.Ample.IsInvertibleModule X w)
      (_hA : Stacks.Ample.IsInvertibleModule X A),
      Nonempty (w ≅ F.twist (-2)) ∧ Nonempty (A ≅ H ⊗ H) ∧
      Scheme.Modules.IsAmple X H ∧ Scheme.Modules.IsAmple X A ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le A = 8 ∧
      ∃ h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H,
        Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧
        MMP.Mori.picardNumber s = 1 ∧
        Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X H h 2) ∧
        ∀ r : ℤ, 0 < r → ∀ (L : X.Modules)
          (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
          Nonempty (A ≅ Stacks.SheafOfModules.schemeTensorPower X L i r) → r ≤ 2

def SuppliedWeightedSexticStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (F : SexticEquation k),
    SexticAdmissible F → WeightedSexticConclusion F

def WeightedSexticExampleStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ F : SexticEquation k, SexticAdmissible F ∧ Nonempty F.model ∧ WeightedSexticConclusion F

/-- A finite literal exponent set for all degree-six weighted monomials. -/
abbrev SexticExponent := {d : Fin 5 → Fin 7 // ∑ i, sexticWeights i * (d i : ℕ) = 6}

abbrev CoefficientRing (k : Type u) [Field k] := MvPolynomial SexticExponent k
abbrev CoefficientSpace (k : Type u) [Field k] := Spec (.of (CoefficientRing k))

def universalSexticPolynomial (k : Type u) [Field k] :
    MvPolynomial (Fin 5) (CoefficientRing k) :=
  ∑ d : SexticExponent,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (d.val i : ℕ)))
      (MvPolynomial.X d)

/-- The admissible locus in the actual sextic coefficient scheme, with smooth fibres and their invariants. -/
def WeightedSexticParameterOpenStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ W : SexticEquation (CoefficientRing k), W.polynomial = universalSexticPolynomial k ∧
      ∃ U : (CoefficientSpace k).Opens, Nonempty U ∧
        (∀ t : CoefficientSpace k, t ∈ U → Smooth (W.toSpec.fiberToSpecResidueField t)) ∧
        (∃ c : SexticExponent → k,
          (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval c).toRingHom))
            (IsLocalRing.closedPoint k) ∈ U) ∧
        (∀ c : SexticExponent → k,
          (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval c).toRingHom))
            (IsLocalRing.closedPoint k) ∈ U ↔ SexticAdmissible (W.map (MvPolynomial.aeval c).toRingHom)) ∧
        ∀ c : SexticExponent → k, SexticAdmissible (W.map (MvPolynomial.aeval c).toRingHom) →
          WeightedSexticConclusion (W.map (MvPolynomial.aeval c).toRingHom)

/-- Independently expanded invariants on the quotient scheme over the original coefficient field. -/
def ExpandedWeightedInvariants {k : Type u} [Field k] (W : SexticEquation k) : Prop :=
  let Y := AlgebraicGeometry.Proj W.grading
  let f := W.toSpec
  let L := twistingSheaf W.grading (1 : ℤ)
  let Ω := Scheme.Hom.relativeDifferentialForms f 3
  let M := sheafDual Ω
  IsProjectiveVariety k f ∧ Smooth f ∧ IsIntegral Y ∧
    ∃ (dim : topologicalKrullDim Y = 3) (_ : IsProper f)
      (_ : Stacks.Ample.IsInvertibleModule Y L) (_ : Stacks.Ample.IsInvertibleModule Y Ω)
      (_ : Stacks.Ample.IsInvertibleModule Y M),
      Nonempty (Ω ≅ twistingSheaf W.grading (-2 : ℤ)) ∧ Nonempty (M ≅ L ⊗ L) ∧
      Scheme.Modules.IsAmple Y L ∧ Scheme.Modules.IsAmple Y M ∧
      selfIntersectionNumber k f (𝟙 Y) 3 dim.le L = 1 ∧
      selfIntersectionNumber k f (𝟙 Y) 3 dim.le M = 8 ∧
      ∃ inv : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L,
        Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L inv)) ∧
        MMP.Mori.picardNumber f = 1 ∧
        Nonempty (M ≅ Stacks.SheafOfModules.schemeTensorPower Y L inv 2) ∧
        ∀ n : ℤ, 0 < n → ∀ (N : Y.Modules)
          (i : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N),
          Nonempty (M ≅ Stacks.SheafOfModules.schemeTensorPower Y N i n) → n ≤ 2

def ExpandedAdmissible {k : Type u} [Field k] (W : SexticEquation k) : Prop :=
  W.polynomial.coeff (Finsupp.single (3 : Fin 5) 3) ≠ 0 ∧
  W.polynomial.coeff (Finsupp.single (4 : Fin 5) 2) ≠ 0 ∧ Smooth W.toSpec

def ExpandedWeightedSupplied : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (W : SexticEquation k),
    ExpandedAdmissible W → ExpandedWeightedInvariants W

def ExpandedWeightedExample : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ W : SexticEquation k, ExpandedAdmissible W ∧ Nonempty (AlgebraicGeometry.Proj W.grading) ∧
      ExpandedWeightedInvariants W

def ExpandedWeightedLocus : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ W : SexticEquation (MvPolynomial SexticExponent k), W.polynomial = universalSexticPolynomial k ∧
      ∃ V : (Spec (.of (MvPolynomial SexticExponent k))).Opens, Nonempty V ∧
        (∀ t : (Spec (.of (MvPolynomial SexticExponent k))), t ∈ V →
          Smooth (W.toSpec.fiberToSpecResidueField t)) ∧
        (∃ a : SexticExponent → k,
          (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom))
            (IsLocalRing.closedPoint k) ∈ V) ∧
        (∀ a : SexticExponent → k,
          (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom))
            (IsLocalRing.closedPoint k) ∈ V ↔ ExpandedAdmissible (W.map (MvPolynomial.aeval a).toRingHom)) ∧
        ∀ a : SexticExponent → k, ExpandedAdmissible (W.map (MvPolynomial.aeval a).toRingHom) →
          ExpandedWeightedInvariants (W.map (MvPolynomial.aeval a).toRingHom)

example : SuppliedWeightedSexticStatement.{u} = ExpandedWeightedSupplied.{u} := rfl
example : WeightedSexticExampleStatement.{u} = ExpandedWeightedExample.{u} := rfl
example : WeightedSexticParameterOpenStatement.{u} = ExpandedWeightedLocus.{u} := rfl

example : IntrinsicDegreeOneRecognitionStatement.{u} = ExpandedIntrinsicDegreeOneRecognition.{u} := rfl

end
end FanoThreefolds.PanelB.DegreeOne
end

section
/-! Degree bounds for the primitive polarization and the reduction from numerical Picard rank one. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.SheafOfModules (schemeTensorPower)
universe u

namespace FanoThreefolds.PanelB.DegreeBound

@[instance_reducible] noncomputable local instance targetMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Conditional integral-Picard version of the exact degree bound. The redundant
numerical-rho hypothesis can be restored in a public wrapper by the coordinator;
the stronger formulation here requires the actual integral generator itself. -/
def PrimitiveIndexTwoDegreeBoundStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
    Scheme.Modules.IsAmple X H →
    Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) →
    1 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H ∧
      selfIntersectionNumber k s (𝟙 X) 3 hd.le H ≤ 5

/-- The separate rank-one Fano reduction obligation. Numerical rho=1 is input,
integral Picard generation is output, and the positive anticanonical root is an
actual tensor-power isomorphism. This is not supplied by the cubic rho lemma. -/
def RankOneFanoPrimitiveGeneratorStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (_hd : topologicalKrullDim X = 3)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))],
    Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)) →
    MMP.Mori.picardNumber s = 1 →
    ∃ (H : X.Modules)
      (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H),
      Scheme.Modules.IsAmple X H ∧
      Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) ∧
      ∃ r : ℤ, 0 < r ∧
        Nonempty (sheafDual (canonicalBundle s) ≅ schemeTensorPower X H hH r)

/-- Unconditional numerical exhaustion from conventional rho and exact index.
This requires BOTH preceding obligations and tensor-power transport; it is not a
model or deformation-family theorem. Exact index is integral Picard divisibility. -/
def RankOneExactIndexTwoAllowedDegreesStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3)
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (hA : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      (sheafDual (canonicalBundle s))),
    Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)) →
    MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ l : X.picardGroup,
      X.picardClass (sheafDual (canonicalBundle s)) hA = r • l} 2 →
    ∃ (H : X.Modules)
      (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
      (hHi : Stacks.Ample.IsInvertibleModule X H),
      letI : Stacks.Ample.IsInvertibleModule X H := hHi
      Scheme.Modules.IsAmple X H ∧
      Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)) ∧
      Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H) ∧
      (selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1 ∨
       selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 2 ∨
       selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3 ∨
       selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4 ∨
       selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5)


/-- Independent expansion with the anticanonical sheaf formed from actual three-forms. -/
def ExpandedPrimitiveBound : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dim : topologicalKrullDim Y = 3) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (line : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L),
    Scheme.Modules.IsAmple Y L →
    Nonempty (Stacks.SheafOfModules.dualSheaf Y.presheaf Y.ringCatSheaf.2
      (Scheme.Hom.relativeDifferentialForms f 3) ≅ Stacks.SheafOfModules.schemeTensor Y L L) →
    Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L line)) →
    1 ≤ intersectionNumber K f (𝟙 Y) 3 dim.le (fun _ => L) ∧
      intersectionNumber K f (𝟙 Y) 3 dim.le (fun _ => L) ≤ 5

example : PrimitiveIndexTwoDegreeBoundStatement.{u} = ExpandedPrimitiveBound.{u} := rfl

def ExpandedRankOneGenerator : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (_dim : topologicalKrullDim Y = 3)
    [Stacks.Ample.IsInvertibleModule Y (sheafDual (Scheme.Hom.relativeDifferentialForms f 3))],
    Scheme.Modules.IsAmple Y (sheafDual (Scheme.Hom.relativeDifferentialForms f 3)) →
    MMP.Mori.picardNumber f = 1 →
    ∃ (L : Y.Modules) (line : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple Y L ∧
      Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L line)) ∧
      ∃ n : ℤ, 0 < n ∧
        Nonempty (sheafDual (Scheme.Hom.relativeDifferentialForms f 3) ≅
          Stacks.SheafOfModules.schemeTensorPower Y L line n)

example : RankOneFanoPrimitiveGeneratorStatement.{u} = ExpandedRankOneGenerator.{u} := rfl

def ExpandedIndexTwoDegrees : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (Y : Scheme.{u})
    (f : Y ⟶ Spec (.of K)) [IsProjectiveVariety K f] [Smooth f]
    (dim : topologicalKrullDim Y = 3)
    [Stacks.Ample.IsInvertibleModule Y (sheafDual (Scheme.Hom.relativeDifferentialForms f 3))]
    (lineA : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf
      (sheafDual (Scheme.Hom.relativeDifferentialForms f 3))),
    Scheme.Modules.IsAmple Y (sheafDual (Scheme.Hom.relativeDifferentialForms f 3)) →
    MMP.Mori.picardNumber f = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ x : Y.picardGroup,
      Y.picardClass (sheafDual (Scheme.Hom.relativeDifferentialForms f 3)) lineA = n • x} 2 →
    ∃ (L : Y.Modules) (i : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
      (invertible : Stacks.Ample.IsInvertibleModule Y L),
      letI : Stacks.Ample.IsInvertibleModule Y L := invertible
      let d := intersectionNumber K f (𝟙 Y) 3 dim.le (fun _ => L)
      Scheme.Modules.IsAmple Y L ∧
      Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass L i)) ∧
      Nonempty (sheafDual (Scheme.Hom.relativeDifferentialForms f 3) ≅ Stacks.SheafOfModules.schemeTensor Y L L) ∧
      (d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5)

example : RankOneExactIndexTwoAllowedDegreesStatement.{u} = ExpandedIndexTwoDegrees.{u} := rfl

end FanoThreefolds.PanelB.DegreeBound
end

section
/-! The incidence family of bidegree (3,1) and its polynomial coefficient points. -/
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.SheafOfModules.TensorStalkRingedSpace (toTensorSheafSection)
open scoped TensorProduct

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible
noncomputable section

abbrev CubicExponents := Stacks.UniversalForms.Exponents 4 3
abbrev CoefficientIndex := Stacks.UniversalForms.CoeffIndex 4 1 3

variable (k : Type u) [Field k]

abbrev coefficientGrading := MvPolynomial.homogeneousSubmodule CoefficientIndex k
abbrev coefficientProjectiveSpace : Scheme.{u} := Proj (coefficientGrading k)
abbrev ambientProjectiveSpace : Scheme.{u} := Proj (polyGrading k 4)

def coefficientStructure : coefficientProjectiveSpace k ⟶ Spec (.of k) :=
  Proj.toSpecZero (coefficientGrading k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k ↥(coefficientGrading k 0)))

abbrev productScheme : Scheme.{u} :=
  pullback (projToSpecCoeff k 4) (coefficientStructure k)

abbrev firstProjection : productScheme k ⟶ ambientProjectiveSpace k :=
  pullback.fst (projToSpecCoeff k 4) (coefficientStructure k)

abbrev secondProjection : productScheme k ⟶ coefficientProjectiveSpace k :=
  pullback.snd (projToSpecCoeff k 4) (coefficientStructure k)

abbrev ambientCubicLine : (ambientProjectiveSpace k).Modules :=
  twistingSheaf (polyGrading k 4) (3 : ℤ)

abbrev coefficientLine : (coefficientProjectiveSpace k).Modules :=
  twistingSheaf (coefficientGrading k) (1 : ℤ)

abbrev pulledAmbientLine : (productScheme k).Modules :=
  (Scheme.Modules.pullback (firstProjection k)).obj (ambientCubicLine k)

abbrev pulledCoefficientLine : (productScheme k).Modules :=
  (Scheme.Modules.pullback (secondProjection k)).obj (coefficientLine k)

/-- The literal sheaf tensor product pr1*O(3) tensor pr2*O(1), without an unchosen
monoidal instance. This is the same spelling consumed by toTensorSheafSection. -/
abbrev universalLine : (productScheme k).Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨(productScheme k).toRingedSpace.presheaf, (productScheme k).toRingedSpace.IsSheaf⟩).obj
      (pulledAmbientLine k)).obj (pulledCoefficientLine k)

instance ambientCubicLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (Proj (polyGrading k 4)) (ambientCubicLine k) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 4) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) 3

instance coefficientLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (coefficientProjectiveSpace k) (coefficientLine k) := by
  apply Stacks.AlgebraicGeometry.Tag0B5QAmpleRoute.isInvertibleModule_twistingSheaf_of_adjoin_degree_one
  have range_one : Set.range (fun f : coefficientGrading k 1 => (f : MvPolynomial CoefficientIndex k)) =
      (coefficientGrading k 1 : Set (MvPolynomial CoefficientIndex k)) := Subtype.range_coe
  rw [range_one]
  exact MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top CoefficientIndex k

instance pulledAmbientLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (productScheme k) (pulledAmbientLine k) :=
  Stacks.Divisors.pullback_isInvertible _ _

instance pulledCoefficientLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (productScheme k) (pulledCoefficientLine k) :=
  Stacks.Divisors.pullback_isInvertible _ _

instance universalLine_isInvertible :
    Stacks.Ample.IsInvertibleModule (productScheme k) (universalLine k) := by
  let W := productScheme k
  let L := pulledAmbientLine k
  let M := pulledCoefficientLine k
  letI : Stacks.SheafOfModules.IsInvertible W.presheaf W.ringCatIsSheaf L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
  letI : Stacks.SheafOfModules.IsInvertible W.presheaf W.ringCatIsSheaf M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.SheafOfModules.isInvertible_tensorSheaf W.presheaf W.ringCatIsSheaf L M)

def monomialCubic (e : CubicExponents) : polyGrading k 4 3 :=
  ⟨MvPolynomial.monomial e.1 1, (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (MvPolynomial.isHomogeneous_monomial _
      (Stacks.UniversalForms.degree_of_mem_exponents 4 3 e.2))⟩

def coefficientLinearForm (e : CubicExponents) : coefficientGrading k 1 :=
  ⟨MvPolynomial.X (0, e), (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (MvPolynomial.isHomogeneous_X k (0, e))⟩

/-- The actual universal section is the sum of the tensor products a_e times x^e.
The a_e are sections of O(1), not global functions on coefficient projective space. -/
def universalSection : Γ(universalLine k, ⊤) :=
  ∑ e : CubicExponents,
    toTensorSheafSection (productScheme k).toRingedSpace
      (pulledAmbientLine k) (pulledCoefficientLine k) (op ⊤)
      ((pullbackGlobalSections (firstProjection k) (ambientCubicLine k)
          (degreeSection (polyGrading k 4) 3 (monomialCubic k e))) ⊗ₜ[Γ(productScheme k, ⊤)]
        (pullbackGlobalSections (secondProjection k) (coefficientLine k)
          (degreeSection (coefficientGrading k) 1 (coefficientLinearForm k e))))

def universalIdeal : (productScheme k).IdealSheafData :=
  zeroScheme (productScheme k) (universalLine k) (universalSection k)

theorem universalIdeal_isLocallyPrincipal :
    Stacks.Divisors.IsLocallyPrincipal (universalIdeal k) :=
  AlgebraicGeometry.isLocallyPrincipal_zeroScheme _ _ _

abbrev universalScheme : Scheme.{u} := (universalIdeal k).subscheme
abbrev universalInclusion : universalScheme k ⟶ productScheme k :=
  (universalIdeal k).subschemeι

def universalProjection : universalScheme k ⟶ coefficientProjectiveSpace k :=
  universalInclusion k ≫ secondProjection k


end
end FanoThreefolds.PanelB.CubicFamily
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily.Points
noncomputable section

abbrev CoefficientIndex := Stacks.UniversalForms.CoeffIndex 4 1 3

variable (k : Type u) [Field k]

abbrev coefficientGrading := MvPolynomial.homogeneousSubmodule CoefficientIndex k

/-- Send a_e to c_e t, so the source coefficient degree becomes the usual degree in t. -/
def coefficientLineHom (c : CoefficientIndex → k) : coefficientGrading k →+*ᵍ polyGrading k 0 where
  __ := MvPolynomial.eval₂Hom MvPolynomial.C (fun e => C (c e) * X (0 : Fin 1))
  map_mem hp := (MvPolynomial.mem_homogeneousSubmodule _ _).2 (by
    have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp).aeval
      (fun e => C (c e) * X (0 : Fin 1))
      (fun e => (MvPolynomial.isHomogeneous_X k (0 : Fin 1)).C_mul (c e))
    simpa [one_mul] using h)

theorem coefficientLineHom_surjective (c : CoefficientIndex → k)
    (a : CoefficientIndex) (ha : c a ≠ 0) :
    Function.Surjective (coefficientLineHom k c) := by
  have hx : coefficientLineHom k c (C ((c a)⁻¹) * X a) = X (0 : Fin 1) := by
    rw [map_mul]
    change MvPolynomial.eval₂Hom C (fun e => C (c e) * X (0 : Fin 1)) (C ((c a)⁻¹)) *
      MvPolynomial.eval₂Hom C (fun e => C (c e) * X (0 : Fin 1)) (X a) = X (0 : Fin 1)
    rw [eval₂Hom_C,eval₂Hom_X']
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  intro q
  induction q using MvPolynomial.induction_on with
  | C r => exact ⟨C r, by simp [coefficientLineHom]⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by rw [map_add, hp', hq']⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * (C ((c a)⁻¹) * X a), ?_⟩
    have hi : i = (0 : Fin (0 + 1)) := Fin.ext (by omega)
    rw [map_mul,hp',hx,hi]

/-- The canonical empty-variable polynomial chart in Proj k[t]. -/
local instance zeroChartVariablesIsEmpty : IsEmpty {j : Fin 1 // j ≠ (0 : Fin 1)} :=
  ⟨fun j => j.2 (Subsingleton.elim j.1 0)⟩

def zeroSpaceChartRingEquiv :
    HomogeneousLocalization.Away (polyGrading k 0) (X (0 : Fin 1)) ≃+* k :=
  (RingEquiv.ofBijective (chartHom k 0 0)
    ⟨chartHom_injective k 0 0, chartHom_surjective k 0 0⟩).symm.trans
      (MvPolynomial.isEmptyAlgEquiv k {j : Fin 1 // j ≠ (0 : Fin 1)}).toRingEquiv

def zeroSpacePoint : Spec (.of k) ⟶ Proj (polyGrading k 0) :=
  Spec.map (CommRingCat.ofHom (zeroSpaceChartRingEquiv k).toRingHom) ≫
    Proj.awayι (polyGrading k 0) (X (0 : Fin 1)) (X_mem_one k 0 0) Nat.one_pos

theorem zeroSpaceChartRingEquiv_coeff (r : k) :
    zeroSpaceChartRingEquiv k (coeffToAway k 0 0 r) = r := by
  let chart := RingEquiv.ofBijective (chartHom k 0 0)
    ⟨chartHom_injective k 0 0,chartHom_surjective k 0 0⟩
  have h : chart.symm (coeffToAway k 0 0 r) = C r := chart.symm_apply_eq.mpr (chartHom_C k 0 0 r).symm
  change (MvPolynomial.isEmptyAlgEquiv k {j : Fin 1 // j ≠ (0 : Fin 1)})
    (chart.symm (coeffToAway k 0 0 r)) = r
  rw [h]
  exact (MvPolynomial.isEmptyAlgEquiv k {j : Fin 1 // j ≠ (0 : Fin 1)}).commutes r

theorem zeroSpacePoint_is_over_field : zeroSpacePoint k ≫ projToSpecCoeff k 0 = 𝟙 _ := by
  unfold zeroSpacePoint
  rw [Category.assoc, Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff,
    ← Spec.map_comp]
  have h : (zeroSpaceChartRingEquiv k).toRingHom.comp (coeffToAway k 0 0) = RingHom.id k := by
    ext r
    exact zeroSpaceChartRingEquiv_coeff k r
  change Spec.map (CommRingCat.ofHom
    ((zeroSpaceChartRingEquiv k).toRingHom.comp (coeffToAway k 0 0))) = _
  rw [h]
  simp

def coefficientPoint (c : CoefficientIndex → k) (a : CoefficientIndex) (ha : c a ≠ 0) :
    Spec (.of k) ⟶ Proj (coefficientGrading k) :=
  zeroSpacePoint k ≫ Proj.map (coefficientLineHom k c)
    (Proj.irrelevant_le_map_of_surjective _ (coefficientLineHom_surjective k c a ha))


end
end FanoThreefolds.PanelB.CubicFamily.Points
end
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff coeffGradedHom
  irrelevant_le_map_coeffGradedHom mem_span_X_of_mem_homogeneousSubmodule)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules (schemeTensorPower)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

def coefficientScalarHom : coefficientGrading k →+*ᵍ coefficientGrading K where
  toRingHom := MvPolynomial.map (algebraMap k K)
  map_mem hx := MvPolynomial.IsHomogeneous.map hx _

theorem coefficientScalar_irrelevant :
    HomogeneousIdeal.irrelevant (coefficientGrading K) ≤
      (HomogeneousIdeal.irrelevant (coefficientGrading k)).map (coefficientScalarHom k K) := by
  refine Stacks.AlgebraicGeometry.ProjShared.irrelevant_le_map_of_mem_span _ _ _ (fun d hd g hg => ?_)
  refine Ideal.span_mono ?_ (mem_span_X_of_mem_homogeneousSubmodule hd hg)
  rintro _ ⟨i,rfl⟩
  exact ⟨X i, Set.mem_biUnion (Set.mem_Ioi.mpr Nat.zero_lt_one)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)), by
      exact MvPolynomial.map_X (algebraMap k K) i⟩

def coefficientScalarMap : coefficientProjectiveSpace K ⟶ coefficientProjectiveSpace k :=
  Proj.map (coefficientScalarHom k K) (coefficientScalar_irrelevant k K)

def ambientScalarMap : ambientProjectiveSpace K ⟶ ambientProjectiveSpace k :=
  Proj.map (coeffGradedHom k 4 (algebraMap k K)) (irrelevant_le_map_coeffGradedHom k 4 _)

def scalarStructure : Spec (.of K) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

def coefficientTuple (F : polyGrading K 4 3) (a : CoefficientIndex) : K :=
  F.val.coeff a.2.val

def parameterPoint (F : polyGrading K 4 3) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0) :
    Spec (.of K) ⟶ coefficientProjectiveSpace k :=
  Points.coefficientPoint K (coefficientTuple K F) a ha ≫ coefficientScalarMap k K

abbrev polarization (k : Type u) [Field k] : (universalScheme k).Modules :=
  (Scheme.Modules.pullback (universalInclusion k ≫ firstProjection k)).obj
    (twistingSheaf (polyGrading k 4) (1 : ℤ))

def FiberInvariants {E : Type u} [Field E] (F : polyGrading E 4 3) : Prop :=
  let Y := (cubicIdeal E F).subscheme
  let j := (cubicIdeal E F).subschemeι
  let H := restrictedTwist j 1
  let s := j ≫ projToSpecCoeff E 4
  let A := sheafDual (canonicalBundle s)
  CubicThreefoldConclusion j ∧
  (∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H,
      Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H h))) ∧
    MMP.Mori.picardNumber s = 1 ∧
    ∃ h : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H,
      Nonempty (A ≅ schemeTensorPower Y H h 2) ∧
      ∀ r : ℤ, 0 < r → ∀ (L : Y.Modules)
        (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L),
          Nonempty (A ≅ schemeTensorPower Y L hL r) → r ≤ 2

/-- Actual Cartesian fibers, required over every extension in the original universe.
The displayed two triangles and line-bundle isomorphism fix the ambient embedding and polarization. -/
def HasCubicFiber (F : polyGrading K 4 3) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0) : Prop :=
  let j := (cubicIdeal K F).subschemeι
  let p := parameterPoint k K F a ha
  p ≫ coefficientStructure k = scalarStructure k K ∧
    ∃ f : (cubicIdeal K F).subscheme ⟶ universalScheme k,
      IsPullback f (j ≫ projToSpecCoeff K 4) (universalProjection k) p ∧
      f ≫ universalInclusion k ≫ firstProjection k = j ≫ ambientScalarMap k K ∧
      Nonempty ((Scheme.Modules.pullback f).obj (polarization k) ≅ restrictedTwist j 1)

/-- The nonempty full smooth locus in the projective space of nonzero five-variable
cubic equations up to a scalar, with its polarized universal family. -/
def CubicParameterFamilyStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ U : (coefficientProjectiveSpace k).Opens,
      (∃ (F : polyGrading k 4 3) (a : CoefficientIndex) (ha : coefficientTuple k F a ≠ 0),
        parameterPoint k k F a ha (IsLocalRing.closedPoint k) ∈ U) ∧
      SmoothOfRelativeDimension 3 (universalProjection k ∣_ U) ∧
      IsProper (universalProjection k ∣_ U) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (F : polyGrading K 4 3),
        (F : MvPolynomial (Fin 5) K) ≠ 0 →
        (∃ a : CoefficientIndex, coefficientTuple K F a ≠ 0) ∧
        ∀ (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0),
          HasCubicFiber k K F a ha ∧
          (parameterPoint k K F a ha (IsLocalRing.closedPoint K) ∈ U ↔
            Smooth ((cubicIdeal K F).subschemeι ≫ projToSpecCoeff K 4)) ∧
          (∀ [IsAlgClosed K], parameterPoint k K F a ha (IsLocalRing.closedPoint K) ∈ U →
            FiberInvariants F) ∧
          ∀ (G : polyGrading K 4 3) (b : CoefficientIndex) (hb : coefficientTuple K G b ≠ 0)
            (c : Kˣ), G.val = (c : K) • F.val → parameterPoint k K G b hb = parameterPoint k K F a ha


/-- Independent expression over the literal coefficient Proj. Its Cartesian
square refers directly to the supplied equation scheme and both ambient maps. -/
def ExpandedParameterFamily : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ V : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule CoefficientIndex k)).Opens,
      (∃ (Q : polyGrading k 4 3) (m : CoefficientIndex) (hm : Q.val.coeff m.2.val ≠ 0),
        (Points.coefficientPoint k (fun e => Q.val.coeff e.2.val) m hm ≫
          coefficientScalarMap k k) (IsLocalRing.closedPoint k) ∈ V) ∧
      SmoothOfRelativeDimension 3 (((universalIdeal k).subschemeι ≫ secondProjection k) ∣_ V) ∧
      IsProper (((universalIdeal k).subschemeι ≫ secondProjection k) ∣_ V) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (Q : polyGrading K 4 3), Q.val ≠ 0 →
        (∃ m : CoefficientIndex,Q.val.coeff m.2.val ≠ 0) ∧
        ∀ (m : CoefficientIndex) (hm : Q.val.coeff m.2.val ≠ 0),
          let q := Points.coefficientPoint K (fun e => Q.val.coeff e.2.val) m hm ≫ coefficientScalarMap k K
          let inclusion := (cubicIdeal K Q).subschemeι
          let structureMap := inclusion ≫ projToSpecCoeff K 4
          ((q ≫ coefficientStructure k = Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
            ∃ g : (cubicIdeal K Q).subscheme ⟶ (universalIdeal k).subscheme,
              IsPullback g structureMap ((universalIdeal k).subschemeι ≫ secondProjection k) q ∧
              g ≫ (universalIdeal k).subschemeι ≫ firstProjection k = inclusion ≫ ambientScalarMap k K ∧
              Nonempty ((Scheme.Modules.pullback g).obj
                ((Scheme.Modules.pullback ((universalIdeal k).subschemeι ≫ firstProjection k)).obj
                  (twistingSheaf (polyGrading k 4) (1 : ℤ))) ≅
                (Scheme.Modules.pullback inclusion).obj (twistingSheaf (polyGrading K 4) (1 : ℤ)))) ∧
          (q (IsLocalRing.closedPoint K) ∈ V ↔ Smooth structureMap) ∧
          (∀ [IsAlgClosed K], q (IsLocalRing.closedPoint K) ∈ V →
            CubicThreefoldConclusion inclusion ∧
              (∃ h : Stacks.SheafOfModules.IsInvertible _ _ (restrictedTwist inclusion 1),
                Function.Bijective (zmultiplesHom _ ((cubicIdeal K Q).subscheme.picardClass
                  (restrictedTwist inclusion 1) h))) ∧
              MMP.Mori.picardNumber structureMap = 1 ∧
              ∃ h : Stacks.SheafOfModules.IsInvertible _ _ (restrictedTwist inclusion 1),
                Nonempty (sheafDual (canonicalBundle structureMap) ≅
                  schemeTensorPower (cubicIdeal K Q).subscheme (restrictedTwist inclusion 1) h 2) ∧
                ∀ n : ℤ, 0 < n → ∀ (L : (cubicIdeal K Q).subscheme.Modules)
                  (hL : Stacks.SheafOfModules.IsInvertible _ _ L),
                  Nonempty (sheafDual (canonicalBundle structureMap) ≅
                    schemeTensorPower (cubicIdeal K Q).subscheme L hL n) → n ≤ 2) ∧
          ∀ (P : polyGrading K 4 3) (m' : CoefficientIndex) (hm' : P.val.coeff m'.2.val ≠ 0)
            (unit : Kˣ), P.val = (unit : K) • Q.val →
            Points.coefficientPoint K (fun e => P.val.coeff e.2.val) m' hm' ≫ coefficientScalarMap k K = q

set_option maxRecDepth 8000 in
example : CubicParameterFamilyStatement.{u} = ExpandedParameterFamily.{u} := rfl

end
end FanoThreefolds.PanelB.CubicFamily
end
