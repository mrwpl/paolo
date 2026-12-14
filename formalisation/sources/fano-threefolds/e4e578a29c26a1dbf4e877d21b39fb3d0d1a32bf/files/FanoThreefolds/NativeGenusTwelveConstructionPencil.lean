import FanoThreefolds.NativeGenusTwelveConstructionFamilySmooth
import FanoThreefolds.NativeGenusTwelveConstructionReferenceIntegral
import FanoThreefolds.APIGenusThreeDeformationUnit01
import FanoThreefolds.ClaudeGenusEightExistenceUnit06

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208
open FanoThreefolds.PanelE.Claude20261209.GenusEight.Locus
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (Full)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Family
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] (B : Net k)

/-- The pencil carries the actual ordered equations even at parameters where
the supplied rank condition might fail. -/
def pencil : Net (Polynomial k) := fun t => Matrix.of fun i j =>
  (1 - Polynomial.X) * Polynomial.C (Reference.net k t i j) +
    Polynomial.X * Polynomial.C (B t i j)

theorem at_zero : mapNet (Polynomial.evalRingHom 0) (pencil B) = Reference.net k := by
  funext t
  ext i j
  simp [mapNet,pencil,Polynomial.evalRingHom]

theorem at_one : mapNet (Polynomial.evalRingHom 1) (pencil B) = B := by
  funext t
  ext i j
  simp [mapNet,pencil,Polynomial.evalRingHom]

def baseOpen : (parameterLine k).Opens :=
  letI := proper (pencil B)
  avoidOpen (project (pencil B)) (goodOpen (project (pencil B)) 3)

abbrev baseMap := (baseOpen B).ι ≫ lineToField k
abbrev familyMap := project (pencil B) ∣_ baseOpen B
abbrev inclusionOpen := (project (pencil B) ⁻¹ᵁ baseOpen B).ι
abbrev familyLine := (Scheme.Modules.pullback (inclusionOpen B)).obj (line (pencil B))

theorem smooth_map : SmoothOfRelativeDimension 3 (familyMap B) := by
  let f := project (pencil B)
  let U := baseOpen B
  letI : IsProper f := proper _
  letI : LocallyOfFinitePresentation f := presentation _
  letI := smoothOfRelativeDimension_goodOpen f 3
  exact smoothOfRelativeDimension_of_isPullback_avoid f (goodOpen f 3) 3 U.ι
    (fun z => z.2) (f ⁻¹ᵁ U).ι (f ∣_ U) (isPullback_morphismRestrict f U).flip

theorem proper_map : IsProper (familyMap B) := by
  letI := proper (pencil B)
  exact inferInstanceAs (IsProper (project (pencil B) ∣_ baseOpen B))

theorem line_invertible : Stacks.Ample.IsInvertibleModule _ (familyLine B) := by
  letI := line_inv (pencil B)
  exact isInvertible_pullbackObj (inclusionOpen B) _

theorem point_in_base [IsAlgClosed k] (a : k)
    (full : ∀ c, Full (equations (mapNet (Polynomial.evalRingHom a) (pencil B)) c)) :
    ∃ p : Spec (.of k) ⟶ (baseOpen B).toScheme, p ≫ (baseOpen B).ι = parameterValue a := by
  let f := project (pencil B)
  letI : IsProper f := proper _
  let x := IsLocalRing.closedPoint k
  have onto : Function.Surjective (Polynomial.evalRingHom a) :=
    fun z => ⟨Polynomial.C z, Polynomial.eval_C⟩
  have mem : parameterValue a x ∈ baseOpen B := by
    apply (mem_avoidOpen_iff f (goodOpen f 3) _).mpr
    intro z hz
    obtain ⟨V,hV,sm⟩ := smooth_near (pencil B) (Polynomial.evalRingHom a) onto full z hz
    exact mem_goodOpen f 3 sm hV
  have inc : Set.range (parameterValue a) ⊆ Set.range (baseOpen B).ι := by
    rintro _ ⟨z,rfl⟩
    have hz : parameterValue a z ∈ baseOpen B := (Subsingleton.elim z x).symm ▸ mem
    exact ⟨⟨_,hz⟩,rfl⟩
  exact ⟨IsOpenImmersion.lift (baseOpen B).ι _ inc,IsOpenImmersion.lift_fac _ _ _⟩

theorem over_field {p : Spec (.of k) ⟶ (baseOpen B).toScheme} {a : k}
    (eq : p ≫ (baseOpen B).ι = parameterValue a) : p ≫ baseMap B = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun q => q ≫ lineToField k) eq).trans (parameterValue_over _))

theorem endpoints [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (j : X ⟶ Plane k) [IsClosedImmersion j] [Smooth (j ≫ projToSpecCoeff k orderedDimension)]
    (ker : j.ker = sectionIdeal B) (dim : topologicalKrullDim X ≤ 3) :
    ∃ p q : Spec (.of k) ⟶ (baseOpen B).toScheme,
      p ≫ (baseOpen B).ι = parameterValue 0 ∧ q ≫ (baseOpen B).ι = parameterValue 1 := by
  letI := Reference.smooth_three k
  letI := SmoothOfRelativeDimension.smooth 3 (Reference.structureMap k)
  have zero : ∀ c, Full (equations (mapNet (Polynomial.evalRingHom 0) (pencil B)) c) := by
    rw [at_zero]
    exact full_of_supplied (Reference.inclusion k) (Reference.net k)
      ((Reference.memberKer k).trans (familyIdeal_eq _)) (Reference.dimension k).le
  have one : ∀ c, Full (equations (mapNet (Polynomial.evalRingHom 1) (pencil B)) c) := by
    rw [at_one]
    exact full_of_supplied j B ker dim
  obtain ⟨p,hp⟩ := point_in_base B 0 zero
  obtain ⟨q,hq⟩ := point_in_base B 1 one
  exact ⟨p,q,hp,hq⟩

end
end FanoThreefolds.PanelE.GenusTwelve.Family
