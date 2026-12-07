import FanoThreefolds.LowGenusFormRestriction
import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistGlobalSectionsPolynomial
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible

variable {k : Type u} [Field k] {X : Scheme.{u}} {N : ℕ}
  (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N))

/-- Membership of an actual restricted homogeneous form in a projective
point's prime is evaluated by nonvanishing of the actual pulled-back section. -/
theorem nonvanishing_restrictForms_iff (d : ℕ) (F : polyGrading k N (d*1)) (x : X) :
    x ∈ Stacks.Ample.nonvanishingLocus (PanelG.RegularCut.cutTwist j ((d*1 : ℕ) : ℤ))
      (restrictForms j (d*1) F) ↔ F.val ∉ (j x).asHomogeneousIdeal := by
  let A := polyGrading k N
  let P := AlgebraicGeometry.Proj A
  let T : P.Modules := twistingSheaf A ((d*1 : ℕ) : ℤ)
  let s : Γ(T, ⊤) := degreeSection A (d*1) F
  let U := Proj.basicOpen A F.val
  letI : Stacks.Ample.IsInvertibleModule P T := PanelG.RegularCut.cutBaseInvertible k N _
  have ambient : Stacks.Ample.nonvanishingLocus T s = (U : Set P) :=
    Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen A
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k) Nat.one_pos d F
  have sets : Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback j).obj T)
      (pullbackGlobalSections j T s) = ((j ⁻¹ᵁ U : X.Opens) : Set X) :=
    (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections j T s).symm.trans
      (congrArg (fun V : Set P => j.base ⁻¹' V) ambient)
  let M := (Scheme.Modules.pullback j).obj T
  have loci : Stacks.Ample.nonvanishingLocus M (pullbackSectionTop j T s) =
      ((j ⁻¹ᵁ U : X.Opens) : Set X) :=
    (congrArg (fun z : Γ(M, ⊤) => Stacks.Ample.nonvanishingLocus M z)
      (pullbackGlobalSections_eq_pullbackSectionTop j T s).symm).trans sets
  exact Set.ext_iff.mp loci x

theorem mem_imagePrime_of_equation (d : ℕ) (F : polyGrading k N (d*1))
    (h : PanelG.RegularCut.equationIdeal F ≤ j.ker) (x : X) :
    F.val ∈ (j x).asHomogeneousIdeal := by
  by_contra notmem
  have nonvanishing := (nonvanishing_restrictForms_iff j d F x).2 notmem
  rw [(equationIdeal_le_iff j F).1 h] at nonvanishing
  exact (Set.ext_iff.mp (Stacks.Ample.nonvanishingLocus_zero
    (PanelG.RegularCut.cutTwist j ((d*1 : ℕ) : ℤ))) x).1 nonvanishing

theorem restrictLinear_injective
    (lin : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k N) 1))) :
    Function.Injective (restrictForms j 1) :=
  lin.comp (Stacks.ProjectiveSpace.Cohomology.injective_degreeSection k N 1)

theorem linear_zero_of_mem_genericPrime [IsIntegral X]
    (lin : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k N) 1)))
    (a : polyGrading k N 1) (h : a.val ∈ (j (genericPoint X)).asHomogeneousIdeal) : a = 0 := by
  classical
  let L := PanelG.RegularCut.cutTwist j 1
  let t : Γ(L, ⊤) := restrictForms j 1 a
  letI inv : Stacks.Ample.IsInvertibleModule X L := PanelG.RegularCut.cutTwistInvertible j 1
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    recognitionDivisorInvertible X L
  have z : t = 0 := by
    by_contra nz
    obtain ⟨x,hx⟩ := nonempty_nonvanishingLocus_of_ne_zero L t nz
    have hx' : x ∈ Stacks.Ample.nonvanishingLocus L t :=
      (Set.ext_iff.mp (nonvanishingLocus_sectionsOfTop_eq L t) x).1 hx
    let U := j ⁻¹ᵁ Proj.basicOpen (polyGrading k N) a.val
    have xU : x ∈ U := (nonvanishing_restrictForms_iff j 1 a x).1 hx'
    have ηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open U.isOpen xU
    exact ηU h
  exact restrictLinear_injective j lin (z.trans (map_zero _).symm)

/-- The generic homogeneous prime has no polynomial of total degree at most
one, even if that polynomial was supplied in inhomogeneous form. -/
theorem lowDegree_zero_of_mem_genericPrime [IsIntegral X]
    (lin : Function.Injective (pullbackSectionTop j (twistingSheaf (polyGrading k N) 1)))
    (a : MvPolynomial (Fin (N+1)) k) (mem : a ∈ (j (genericPoint X)).asHomogeneousIdeal)
    (small : a.totalDegree ≤ 1) : a = 0 := by
  let η := j (genericPoint X)
  let I := η.asHomogeneousIdeal.toIdeal
  letI : I.IsPrime := η.isPrime
  rw [← MvPolynomial.sum_homogeneousComponent a]
  apply Finset.sum_eq_zero
  intro d hd
  have dc : d ≤ a.totalDegree := by simpa using Finset.mem_range.mp hd
  let c := MvPolynomial.homogeneousComponent d a
  have deg : c.IsHomogeneous d := MvPolynomial.homogeneousComponent_mem d a
  have hc : c ∈ I := MvPolynomial.homogeneousComponent_mem_of_mem η.asHomogeneousIdeal.isHomogeneous mem d
  change c = 0
  rcases (show d = 0 ∨ d = 1 by omega) with zero | one
  · subst d
    by_contra nz
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (deg.totalDegree nz)
    have unit := (isUnit_iff_ne_zero.mpr (show c.coeff 0 ≠ 0 from
      fun h => nz (eq.trans (by simp [h])))).map (MvPolynomial.C (σ := Fin (N+1)))
    exact I.notMem_of_isUnit ((congrArg IsUnit eq).mpr unit) hc
  · subst d
    exact congrArg Subtype.val (linear_zero_of_mem_genericPrime j lin ⟨c,deg⟩ hc)

end FanoThreefolds.PanelE.LowGenus
