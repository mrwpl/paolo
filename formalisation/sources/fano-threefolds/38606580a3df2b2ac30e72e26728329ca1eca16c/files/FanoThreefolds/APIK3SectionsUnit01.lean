import FanoThreefolds.APIK3SectionsTarget
import FanoThreefolds.LowGenusImagePrimes
import FanoThreefolds.IntrinsicReducedPair
import MMP.AlgebraicGeometry.Bertini.FreeLinearSystem

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges (systemSection coefficientSpace coefficientPoint)

universe u
namespace FanoThreefolds.PanelE.API20261207

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
  Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections.globalSectionsModule
  PanelG.RegularCut.cutTwistInvertible

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Coordinate hyperplanes of a polarized map give a free system on the source.
Bertini and avoidance of the kernel select a nonzero smooth member over `k`. -/
theorem exists_smooth_polarized_member {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [v : IsVariety k s] [Smooth s]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] {n : ℕ}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (e : PanelG.RegularCut.cutTwist j 1 ≅ A) :
    ∃ t : A.sections, t.eval (op ⊤) ≠ 0 ∧
      Smooth ((zeroScheme X A (t.eval (op ⊤))).subschemeι ≫ s) := by
  classical
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  letI : IsVariety k (X ↘ Spec (.of k)) := v
  letI : IsIntegral X := v.toIsIntegral
  let form (i : Fin (n+1)) : polyGrading k n 1 :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X k i⟩
  let b (i : Fin (n+1)) : Γ(A, ⊤) := e.hom.app ⊤ (LowGenus.restrictForms j 1 (form i))
  have cover (x : X) : ∃ i, x ∈ nonvanishingOpen X A (b i) := by
    obtain ⟨i, hi⟩ := Stacks.AlgebraicGeometry.ProjStalkGlobalSections.exists_X_notMem_asHomogeneousIdeal
      k n (j x)
    exact ⟨i, (Stacks.Ample.nonvanishingLocus_congr e _).symm.subset
      ((LowGenus.nonvanishing_restrictForms_iff j 1 (form i) x).2 hi)⟩
  let combination := systemSection (k := k) b
  have single (i : Fin (n+1)) : combination (Pi.single i 1) = b i :=
    (Fintype.linearCombination_apply_single k b i (1 : k)).trans (one_smul k (b i))
  have free : ⨆ c : Fin (n+1) → k, nonvanishingOpen X A (combination c) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Opens.mem_iSup.mpr ⟨Pi.single i 1, (single i).symm ▸ hi⟩
  let ι : (i : PEmpty.{u+1}) → (i.elim : Scheme.{u}) ⟶ X := fun i => i.elim
  letI : ∀ i, IsImmersion (ι i) := fun i => i.elim
  letI : ∀ i, Smooth (ι i ≫ X ↘ Spec (.of k)) := fun i => i.elim
  obtain ⟨O, dense, smooth⟩ := (MMP.Threefold.Bridges.exists_dense_open_smooth_zeroScheme b free ι).1
  letI : Nonempty (coefficientSpace k n) := ⟨coefficientPoint 0⟩
  obtain ⟨y, hy⟩ := dense.nonempty
  obtain ⟨_, ⟨Q, rfl⟩, hyQ, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy O.isOpen
  have hQ : Q ≠ 0 := fun eq => (PrimeSpectrum.mem_basicOpen Q y).mp hyQ (eq ▸ Ideal.zero_mem _)
  have properKer : LinearMap.ker combination ≠ ⊤ := by
    intro all
    obtain ⟨i, hi⟩ := cover (genericPoint X)
    have zero := LinearMap.mem_ker.mp
      (show Pi.single i 1 ∈ LinearMap.ker combination from all ▸ Submodule.mem_top)
    change genericPoint X ∈ Stacks.Ample.nonvanishingLocus A (b i) at hi
    rw [← single i, zero, Stacks.Ample.nonvanishingLocus_zero] at hi
    exact hi
  obtain ⟨c, hc, outside⟩ := fixedReducedPair_coefficientAvoidance Q hQ
    (fun _ : Unit => LinearMap.ker combination) (fun _ => properKer)
  have hO : coefficientPoint c ∈ O := sub (show Q ∉ RingHom.ker (MvPolynomial.eval c) from
    fun h => hc (RingHom.mem_ker.mp h))
  let t := Stacks.SheafOfModules.sectionsOfTop A (combination c)
  have eval : t.eval (op ⊤) = combination c := Stacks.SheafOfModules.sectionsOfTop_eval_top _ _
  refine ⟨t, eval.trans_ne (fun h => outside () (LinearMap.mem_ker.mpr h)), ?_⟩
  rw [eval]
  exact (smooth c hO).1 ‹Smooth s›

end FanoThreefolds.PanelE.API20261207
