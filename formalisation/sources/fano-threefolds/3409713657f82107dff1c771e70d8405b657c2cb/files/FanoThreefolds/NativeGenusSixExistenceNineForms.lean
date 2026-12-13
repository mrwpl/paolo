import FanoThreefolds.NativeGenusSixExistenceModel
import FanoThreefolds.PanelGRegularCutEquations
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.HomogeneousZeros

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open FanoThreefolds.PanelG.RegularCut (equationIdeal cutBaseInvertible)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k : Type u} [Field k]

/-- The five cone equations, the three rows and the ambient quadratic equation. -/
abbrev Nine := Fin 5 ⊕ (Fin 3 ⊕ Unit)

def nineDegree : Nine → ℕ :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 1) (fun _ => 2))

def nineForm (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2) :
    ∀ i : Nine, polyGrading k 10 (nineDegree i)
  | .inl i => coneQuadric k i
  | .inr (.inl j) => L j
  | .inr (.inr _) => F

/-- The given relative section really is the pullback of the degree-two equation. -/
theorem restrictedQuadric_ideal (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2) :
    quadricIdeal L (restrictQuadric L F) = (equationIdeal F).comap (linearIdeal L).subschemeι := by
  let G := polyGrading k 10
  let P := AlgebraicGeometry.Proj G
  let M : P.Modules := twistingSheaf G (2 : ℤ)
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M :=
    @FanoThreefolds.recognitionDivisorInvertible P M (cutBaseInvertible k 10 2)
  exact Stacks.Divisors.zeroScheme_pullback (linearIdeal L).subschemeι M (degreeSection G 2 F)

/-- Equality of ideal sheaves, including the scheme structure of the plane cut. -/
theorem sectionIdeal_eq_ambient (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2) :
    sectionIdeal L (restrictQuadric L F) = coneIdeal k ⊔ (linearIdeal L ⊔ equationIdeal F) := by
  change coneIdeal k ⊔ ((quadricIdeal L (restrictQuadric L F)).subschemeι ≫
    (linearIdeal L).subschemeι).ker = _
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι, restrictedQuadric_ideal,
    Stacks.IdealSheaf.map_comap_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι,
    sup_comm (equationIdeal F)]

theorem sectionIdeal_eq_nine (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2) :
    sectionIdeal L (restrictQuadric L F) = ⨆ i, equationIdeal (nineForm L F i) := by
  rw [sectionIdeal_eq_ambient, iSup_sum, iSup_sum]
  change _ = coneIdeal k ⊔ (linearIdeal L ⊔ ⨆ _ : Unit, equationIdeal F)
  rw [iSup_const]

/-- Membership in the support can be tested in the homogeneous prime of the
original point of projective ten-space, for either degree of equation. -/
theorem mem_equation_support_iff {d : ℕ} (F : polyGrading k 10 d)
    (x : AlgebraicGeometry.Proj (polyGrading k 10)) :
    x ∈ (equationIdeal F).support ↔ F.val ∈ x.asHomogeneousIdeal.toIdeal := by
  let G := polyGrading k 10
  let P := AlgebraicGeometry.Proj G
  let M : P.Modules := twistingSheaf G (d : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P M := cutBaseInvertible k 10 d
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property M :=
    @FanoThreefolds.recognitionDivisorInvertible P M (cutBaseInvertible k 10 d)
  let comparison (n : ℕ) : Prop := ∀ f : G n,
    Stacks.Ample.nonvanishingLocus (X := P) (twistingSheaf G (n : ℤ)) (degreeSection G n f) =
      (Proj.basicOpen G f.val : Set P)
  have prod : comparison (d * 1) :=
    Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 11) k) (d := 1) Nat.one_pos d
  have h : comparison d := (congrArg comparison (Nat.mul_one d)).mp prod
  have zero := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme (X := P) M
    (degreeSection G d F) x
  rw [h F] at zero
  change (F.val ∉ x.asHomogeneousIdeal.toIdeal) ↔ x ∉ (equationIdeal F).support at zero
  exact not_iff_not.mp zero.symm

/-- All nine homogeneous equations have a common nonzero zero over any supplied
algebraically closed field. No genericity or rank condition is needed. -/
theorem nineForm_common_zero [IsAlgClosed k]
    (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2) :
    ∃ p : Fin 11 → k, p ≠ 0 ∧ ∀ i, eval p (nineForm L F i).val = 0 := by
  let e : Nine ≃ Fin 9 := Fintype.equivFinOfCardEq (by decide)
  have pos : ∀ i, 0 < nineDegree i := by
    rintro (i | (j | u)) <;> simp [nineDegree]
  obtain ⟨p, hp, zero⟩ := exists_nonzero_common_zero_of_isHomogeneous k
    (fun i => nineDegree (e.symm i)) (fun i => (nineForm L F (e.symm i)).val)
    (fun i => pos (e.symm i)) (fun i => (nineForm L F (e.symm i)).property) (by decide)
  refine ⟨p, hp, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  exact zero j

/-- A point of the actual section of the cone. The irrelevant ideal is excluded
by a nonzero coordinate, before any smoothness hypothesis is considered. -/
theorem section_nonempty [IsAlgClosed k]
    (L : Fin 3 → polyGrading k 10 1) (F : polyGrading k 10 2) :
    Nonempty (sectionIdeal L (restrictQuadric L F)).subscheme := by
  classical
  obtain ⟨p, hp, zero⟩ := nineForm_common_zero L F
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra! h
    exact hp (funext h)
  let J := RingHom.ker (eval p)
  let x : AlgebraicGeometry.Proj (polyGrading k 10) :=
    ⟨J.homogeneousCore (polyGrading k 10), (RingHom.ker_isPrime (eval p)).homogeneousCore, by
      intro le
      have hm : X j ∈ J := (Ideal.toIdeal_homogeneousCore_le _ J)
        (le (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
          (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one k 10 j)))
      exact hj (by simpa [J, RingHom.mem_ker] using hm)⟩
  let D := sectionIdeal L (restrictQuadric L F)
  have hx : x ∈ D.support := by
    dsimp only [D]
    rw [sectionIdeal_eq_nine, Scheme.IdealSheafData.support_iSup]
    apply Closeds.mem_iInf.mpr
    intro i
    exact (mem_equation_support_iff (nineForm L F i) x).mpr
      (Ideal.mem_homogeneousCore_of_homogeneous_of_mem
        ⟨nineDegree i, (nineForm L F i).property⟩ (RingHom.mem_ker.mpr (zero i)))
  obtain ⟨z, _⟩ := (D.range_subschemeι.symm ▸ hx : x ∈ Set.range D.subschemeι)
  exact ⟨z⟩

end
end FanoThreefolds.PanelE.GenusSix.Existence
