import FanoThreefolds.NativeGenusTwelveExistenceCoefficients
import FanoThreefolds.NativeGenusTwelveConstructionFamilySmooth
import FanoThreefolds.NativeGenusTwelveConstructionReferenceIntegral
import FanoThreefolds.ClaudeGenusEightExistenceUnit06
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

open AlgebraicGeometry CategoryTheory MvPolynomial
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Existence
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem smooth_range {X B : Scheme.{u}} (g : X ⟶ B) [Smooth g] :
    IsOpen (Set.range g) := by
  let op : UniversallyOpen g := UniversallyOpen.of_flat g
  exact g.isOpenMap.isOpen_range

/-- Intersect the complement of the proper image of the bad locus with the
open image of the smooth locus. This second condition retains nonemptiness. -/
private theorem open_of_witness {X B : Scheme.{u}} (f : X ⟶ B) [IsProper f]
    [LocallyOfFinitePresentation f] (b : B)
    (localGood : ∀ x : X, f x = b → ∃ V : X.Opens, x ∈ V ∧
      SmoothOfRelativeDimension 3 (V.ι ≫ f)) (hit : ∃ x : X, f x = b) :
    ∃ U : B.Opens, b ∈ U ∧
      ∀ {K : Type u} [Field K] (p : Spec (.of K) ⟶ B), p (IsLocalRing.closedPoint K) ∈ U →
        ∀ {Y : Scheme.{u}} (i : Y ⟶ X) (s : Y ⟶ Spec (.of K)),
          IsPullback i s f p → Nonempty Y ∧ SmoothOfRelativeDimension 3 s := by
  let D := goodOpen f 3
  let rel : SmoothOfRelativeDimension 3 (D.ι ≫ f) := smoothOfRelativeDimension_goodOpen f 3
  let sm : Smooth (D.ι ≫ f) := SmoothOfRelativeDimension.smooth 3 _
  let image : B.Opens := ⟨Set.range (D.ι ≫ f),smooth_range (D.ι ≫ f)⟩
  have allGood (x : X) (h : f x = b) : x ∈ D := by
    obtain ⟨V,hV,sm⟩ := localGood x h
    exact mem_goodOpen f 3 sm hV
  obtain ⟨x,hx⟩ := hit
  refine ⟨avoidOpen f D ⊓ image, ⟨(mem_avoidOpen_iff f D b).mpr allGood,
    ⟨⟨x,allGood x hx⟩,hx⟩⟩,?_⟩
  intro K _ p mem Y i s sq
  obtain ⟨avoid,⟨y,hy⟩⟩ := mem
  exact ⟨nonempty_of_isPullback_image f D p i s sq ⟨D.ι y,y.2,hy⟩,
    smoothOfRelativeDimension_of_isPullback_avoid f D 3 p
      (fun z => by rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]; exact avoid) i s sq⟩

variable (k : Type u) [Field k]

/-- The Cartesian comparison uses the actual frozen section ideal in the
projective space over K. It holds without surjectivity of evaluation. -/
theorem coefficient_fibre {K : Type u} [Field K] [Algebra k K] (a : Index → K) :
    let I := sectionIdeal (netOf a)
    ∃ g : I.subscheme ⟶ Family.total (universal k),
      IsPullback g (I.subschemeι ≫ projToSpecCoeff K orderedDimension)
        (Family.project (universal k)) (coefficientPoint k a) := by
  let I := sectionIdeal (netOf a)
  let φ := eval₂Hom (algebraMap k K) a
  have ker : I.subschemeι.ker = familyIdeal (mapNet φ (universal k)) := by
    dsimp only [φ]
    rw [Scheme.IdealSheafData.ker_subschemeι,specialize,familyIdeal_eq]
  obtain ⟨g,sq,_⟩ := Family.fibre (universal k) φ I.subschemeι ker
  exact ⟨g,sq⟩

variable [IsAlgClosed k] [CharZero k]

private theorem reference_good (x : Family.total (universal k))
    (hx : Family.project (universal k) x =
      coefficientPoint k (referenceTuple k) (IsLocalRing.closedPoint k)) :
    ∃ V : (Family.total (universal k)).Opens, x ∈ V ∧
      SmoothOfRelativeDimension 3 (V.ι ≫ Family.project (universal k)) := by
  let φ := eval₂Hom (algebraMap k k) (referenceTuple k)
  have onto : Function.Surjective φ :=
    fun y => ⟨C y,eval₂Hom_C (algebraMap k k) (referenceTuple k) y⟩
  let rel := Reference.smooth_three k
  let sm := SmoothOfRelativeDimension.smooth 3 (Reference.structureMap k)
  have full : ∀ c, Full (equations (mapNet φ (universal k)) c) := by
    dsimp only [φ]
    rw [specialize,netOf_referenceTuple]
    exact full_of_supplied (Reference.inclusion k) (Reference.net k)
      ((Reference.memberKer k).trans (familyIdeal_eq _)) (Reference.dimension k).le
  exact Family.smooth_near (universal k) φ onto full x hx

omit [IsAlgClosed k] in
private theorem reference_hit :
    ∃ x : Family.total (universal k), Family.project (universal k) x =
      coefficientPoint k (referenceTuple k) (IsLocalRing.closedPoint k) := by
  let φ := eval₂Hom (algebraMap k k) (referenceTuple k)
  have ker : (Reference.inclusion k).ker = familyIdeal (mapNet φ (universal k)) := by
    dsimp only [φ]
    rw [specialize,netOf_referenceTuple]
    exact Reference.memberKer k
  obtain ⟨g,sq,_⟩ := Family.fibre (universal k) φ (Reference.inclusion k) ker
  obtain ⟨z,_⟩ := Reference.common_point k
  refine ⟨g z,?_⟩
  change Family.project (universal k) (g z) = Family.changeBase φ (IsLocalRing.closedPoint k)
  rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply]
  exact congrArg (Family.changeBase φ) (Subsingleton.elim _ _)

/-- A neighbourhood of the explicit tuple, valid over every extension. -/
theorem smooth_open :
    ∃ U : (Space k).Opens, coefficientPoint k (referenceTuple k) (IsLocalRing.closedPoint k) ∈ U ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (a : Index → K),
        coefficientPoint k a (IsLocalRing.closedPoint K) ∈ U →
        let I := sectionIdeal (netOf a)
        Nonempty I.subscheme ∧
          SmoothOfRelativeDimension 3 (I.subschemeι ≫ projToSpecCoeff K orderedDimension) := by
  let proper := Family.proper (universal k)
  let presentation := Family.presentation (universal k)
  obtain ⟨U,mem,good⟩ := open_of_witness (Family.project (universal k))
    (coefficientPoint k (referenceTuple k) (IsLocalRing.closedPoint k))
    (reference_good k) (reference_hit k)
  refine ⟨U,mem,?_⟩
  intro K _ _ a inside
  obtain ⟨g,sq⟩ := coefficient_fibre k a
  exact good (coefficientPoint k a) inside g _ sq

end
end FanoThreefolds.PanelE.GenusTwelve.Existence
