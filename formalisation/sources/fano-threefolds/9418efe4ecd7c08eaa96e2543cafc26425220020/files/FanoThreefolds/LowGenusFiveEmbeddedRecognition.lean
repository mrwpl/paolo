import FanoThreefolds.LowGenusEquationCounts
import FanoThreefolds.LowGenusFiveEmbeddedIdeal
import FanoThreefolds.LowGenusQuadricNet
import FanoThreefolds.LowGenusPrimitiveEquations

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.LowGenus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}

/-- The degree-one branch of the intrinsic genus-five recognition:
when the complete map is a closed immersion, all equations and their prime
prefix are produced from the intrinsic threefold over its supplied field. -/
theorem genusFive_completeIntersection_of_closedImmersion (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (v : AtVolume s dim 8) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsClosedImmersion j] (comp : CompletePolarization s j) :
    GenusFivePresentation s := by
  classical
  obtain ⟨B,ind,inc⟩ := genusFiveEquations s dim v j comp
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let η := j (genericPoint X)
  let p := η.asHomogeneousIdeal.toIdeal
  letI : p.IsPrime := η.isPrime
  have rel (i : Fin 3) : (B i).val ∈ p :=
    mem_imagePrime_of_equation j 2 (B i) (inc i) (genericPoint X)
  have high := completeMap_noTwoProducts s dim v j comp (B 0)
    (fun h => ind.ne_zero 0 (Subtype.ext h)) (inc 0)
  have reg : GenusFive.RegularTriple (B 0) (B 1) (B 2) :=
    QuadricNet.regularTriple_of_equations B ind p rel
      (lowDegree_zero_of_mem_genericPrime j comp.2.2.1) high
  have ideals : GenusFive.tripleIdeal (B 0) (B 1) (B 2) ≤ j.ker :=
    sup_le (sup_le (inc 0) (inc 1)) (inc 2)
  refine ⟨j,inferInstance,comp,B 0,B 1,B 2,reg,?_⟩
  obtain ⟨overk,⟨pol⟩,_⟩ := comp
  subst s
  let s := j ≫ projToSpecCoeff k 6
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨one,_,_⟩ := sectionRanks s dim v
  have seven : Module.finrank k (globalSectionsOverField k s H) = 7 := by
    change 2 * (Module.finrank k (globalSectionsOverField k s H) : ℤ) = 8+6 at one
    omega
  exact genusFive_ideal_of_polarized_embedding j dim H (Iso.refl _) v.1 pol seven
    (B 0) (B 1) (B 2) reg ideals

end FanoThreefolds.PanelE.LowGenus
