import FanoThreefolds.LowGenusPrimeAvoidance
import FanoThreefolds.LowGenusImagePrimes
import FanoThreefolds.LowGenusTargets
import FanoThreefolds.PanelEAnticanonicalSectionCurve
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible

/-- No nonzero quadric in the scheme ideal of the complete anticanonical map
can be a sum of two products of linear forms, even when the map is not an immersion. -/
theorem completeMap_noTwoProducts {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) {d : ℤ} (v : AtVolume s dim d)
    {N : ℕ} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (comp : CompletePolarization s j)
    (Q : polyGrading k N 2) (nz : Q.val ≠ 0) (inc : PanelG.RegularCut.equationIdeal Q ≤ j.ker) :
    ¬ ∃ l : Fin 4 → polyGrading k N 1,
      Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val := by
  classical
  obtain ⟨tri,⟨pol⟩,full⟩ := comp
  subst s
  let q := j ≫ projToSpecCoeff k N
  let A := sheafDual (canonicalBundle q)
  let H := PanelG.RegularCut.cutTwist j 1
  letI aInv : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible q dim
  letI hInv : Stacks.Ample.IsInvertibleModule X H := PanelG.RegularCut.cutTwistInvertible j 1
  obtain ⟨amp,rho,index,_⟩ := v
  have aH : Scheme.Modules.IsAmple X H := Scheme.Modules.isAmple_of_iso pol.symm amp
  have cls : X.picardClass H hInv = X.picardClass A aInv := (X.picardClass_eq_iff _ _ _ _).mpr ⟨pol⟩
  have gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hInv)) := by
    rw [cls]
    exact indexOneAnticanonicalGenerator q dim amp rho index
  let L : polyGrading k N 1 →ₗ[k] globalSectionsOverField k q H := restrictForms j 1
  have inj : Function.Injective L := restrictLinear_injective j full.1
  let P (x : X) := (j x).asHomogeneousIdeal.toIdeal
  refine QuadricFactorial.noTwoProducts_of_prime_avoidance P (fun x => (j x).isPrime)
    (genericPoint X) (linear_zero_of_mem_genericPrime j full.1) ?_ Q nz (mem_imagePrime_of_equation j 2 Q inc)
  intro a c b nonzero outside outside'
  let T : Finset (globalSectionsOverField k q H) := {L c,L b}
  have transfer {z : polyGrading k N 1} (off : z ∉ Submodule.span k {a}) :
      L z ∉ Submodule.span k {L a} := by
    intro mem
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
    exact off (Submodule.mem_span_singleton.mpr ⟨r,inj ((map_smul L r a).trans hr)⟩)
  have avoids (z) (hz : z ∈ T) : z ∉ Submodule.span k {L a} := by
    change z ∈ insert (L c) {L b} at hz
    rcases Finset.mem_insert.mp hz with first | second
    · rw [first]
      exact transfer outside
    · rw [Finset.mem_singleton.mp second]
      exact transfer outside'
  obtain ⟨x,_,on,off⟩ := primitiveMember_closedPoint_avoid_sections q dim H pol aH gen (L a)
    (fun zero => nonzero (inj (zero.trans (map_zero L).symm))) T avoids
  refine ⟨x,?_,(nonvanishing_restrictForms_iff j 1 c x).1 (off (L c) (by simp [T])),
    (nonvanishing_restrictForms_iff j 1 b x).1 (off (L b) (by simp [T]))⟩
  by_contra out
  have nv := (nonvanishing_restrictForms_iff j 1 a x).2 out
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (L a) x).mp nv on

end FanoThreefolds.PanelE.LowGenus
