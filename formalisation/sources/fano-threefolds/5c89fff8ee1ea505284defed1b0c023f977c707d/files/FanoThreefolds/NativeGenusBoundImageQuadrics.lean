import FanoThreefolds.NativeGenusBoundProjectionCore
import FanoThreefolds.LowGenusEquationCounts
import FanoThreefolds.LowGenusPrimitiveEquations
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Projection
open LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible

variable {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}

section GenericPoint

variable (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsIntegral X]

/-- A form in the homogeneous prime of the generic point vanishes
scheme-theoretically on the whole integral source. -/
theorem equation_of_generic (d : ℕ) :
    ∀ F : polyGrading k N d, F.val ∈ (j (genericPoint X)).asHomogeneousIdeal →
      PanelG.RegularCut.equationIdeal F ≤ j.ker := by
  rw [← Nat.mul_one d]
  intro F h
  apply (equationIdeal_le_iff j F).mpr
  let L := PanelG.RegularCut.cutTwist j ((d*1 : ℕ) : ℤ)
  let t : Γ(L, ⊤) := restrictForms j (d*1) F
  letI : Stacks.Ample.IsInvertibleModule X L := PanelG.RegularCut.cutTwistInvertible j _
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    recognitionDivisorInvertible X L
  by_contra nz
  obtain ⟨x,hx⟩ := nonempty_nonvanishingLocus_of_ne_zero L t nz
  have ht : x ∈ Stacks.Ample.nonvanishingLocus L t :=
    (Set.ext_iff.mp (nonvanishingLocus_sectionsOfTop_eq L t) x).1 hx
  let U := j ⁻¹ᵁ Proj.basicOpen (polyGrading k N) F.val
  have inside : x ∈ U := (nonvanishing_restrictForms_iff j d F x).mp ht
  have open_at : genericPoint X ∈ U := (genericPoint_specializes x).mem_open U.isOpen inside
  exact open_at h

/-- A specialization of the projective image of the generic point
belongs to the actual image of the closed immersion. -/
theorem in_image_of_prime_le [IsClosedImmersion j] (x : AlgebraicGeometry.Proj (polyGrading k N))
    (le : (j (genericPoint X)).asHomogeneousIdeal.toIdeal ≤ x.asHomogeneousIdeal.toIdeal) :
    x ∈ Set.range j := by
  have h : x ∈ closure ({j (genericPoint X)} : Set (AlgebraicGeometry.Proj (polyGrading k N))) :=
    (ProjectiveSpectrum.le_iff_mem_closure _ (j (genericPoint X)) x).mp le
  have sub : ({j (genericPoint X)} : Set (AlgebraicGeometry.Proj (polyGrading k N))) ⊆
      Set.range j := Set.singleton_subset_iff.mpr (Set.mem_range_self (genericPoint X))
  exact closure_minimal sub j.isClosedEmbedding.isClosed_range h

end GenericPoint

/-- Remove the other components of a projective zero locus. On the resulting
open, every prime in the locus specializing to a given point contains
the selected minimal prime. This also applies to primes of parametrized lines. -/
theorem isolate_component (I : Ideal (MvPolynomial (Fin (N+1)) k))
    (η : AlgebraicGeometry.Proj (polyGrading k N))
    (min : η.asHomogeneousIdeal.toIdeal ∈ I.minimalPrimes) :
    ∃ U : (AlgebraicGeometry.Proj (polyGrading k N)).Opens, η ∈ U ∧
      ∀ x ∈ U, ∀ q : Ideal (MvPolynomial (Fin (N+1)) k), q.IsPrime →
        I ≤ q → q ≤ x.asHomogeneousIdeal.toIdeal → η.asHomogeneousIdeal.toIdeal ≤ q := by
  classical
  let P := η.asHomogeneousIdeal.toIdeal
  let bad := I.minimalPrimes \ {P}
  let outside (q : Ideal (MvPolynomial (Fin (N+1)) k)) :=
    (ProjectiveSpectrum.zeroLocus (polyGrading k N) (q : Set _))ᶜ
  have finite : bad.Finite := I.finite_minimalPrimes_of_isNoetherianRing.sdiff
  let U : (AlgebraicGeometry.Proj (polyGrading k N)).Opens :=
    ⟨⋂ q ∈ bad, outside q,finite.isOpen_biInter
      (fun q _ => (ProjectiveSpectrum.isClosed_zeroLocus (polyGrading k N)
        (q : Set (MvPolynomial (Fin (N+1)) k))).isOpen_compl)⟩
  refine ⟨U,?_,?_⟩
  · change η ∈ ⋂ q ∈ bad, outside q
    refine Set.mem_iInter₂.mpr fun q hq le => ?_
    change q ≤ P at le
    have eq : q = P := le_antisymm le (min.2 hq.1.1 le)
    exact hq.2 eq
  · intro x hx q hq le sx
    change x ∈ ⋂ r ∈ bad, outside r at hx
    letI : q.IsPrime := hq
    obtain ⟨r,hr,rq⟩ := Ideal.exists_minimalPrimes_le le
    have eq : r = P := by
      by_contra neq
      have off : x ∈ outside r := Set.mem_iInter₂.mp hx r ⟨hr,neq⟩
      exact off (show r ≤ x.asHomogeneousIdeal.toIdeal from rq.trans sx)
    exact eq.ge.trans rq

variable [IsAlgClosed k] [CharZero k] (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

/-- Exactly the count needed to exclude a larger component is available
already from the dimensions of the degree-two spaces, without normal
generation of the anticanonical ring. -/
theorem image_quadrics {n : ℕ} (v : AtVolume s dim (2 * (n : ℤ) + 8))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) (comp : CompletePolarization s j) :
    ∃ F : Fin (count n) → polyGrading k (n+6) 2, LinearIndependent k F ∧
      ∀ i, PanelG.RegularCut.equationIdeal (F i) ≤ j.ker := by
  letI : IsProper (j ≫ projToSpecCoeff k (n+6)) := comp.1.symm ▸ inferInstanceAs (IsProper s)
  obtain ⟨_,sq,_⟩ := sectionRanks s dim v
  have dim2 := rankRestrictedTwist s dim j comp 2
  have ambient : Module.finrank k (polyGrading k (n+6) 2) = count n + 5 * (n+5) := by
    change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin (n+7)) k 2) = _
    rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
    change count (n+5) = _
    rw [count_succ (n+4),count_succ (n+3),count_succ (n+2),count_succ (n+1),count_succ n]
    omega
  apply existsIndependentEquations j 2 (count n) (count_pos n)
  change count n + Module.finrank k (globalSectionsOverField k (j ≫ projToSpecCoeff k (n+6))
    (PanelG.RegularCut.cutTwist j (2 : ℤ))) ≤ _
  rw [dim2,ambient]
  omega

theorem no_lowRank_at_generic [IsIntegral X] {d : ℤ} (v : AtVolume s dim d)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) (comp : CompletePolarization s j) :
    ¬ LowRank N (j (genericPoint X)).asHomogeneousIdeal.toIdeal := by
  rintro ⟨Q,nz,mem,pair⟩
  exact completeMap_noTwoProducts s dim v j comp Q
    (fun h => nz (Subtype.ext h)) (equation_of_generic j 2 Q mem) pair

end FanoThreefolds.PanelE.GenusBound.Projection
