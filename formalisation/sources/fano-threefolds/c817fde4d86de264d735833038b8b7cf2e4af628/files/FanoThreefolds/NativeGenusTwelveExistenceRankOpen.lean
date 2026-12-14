import FanoThreefolds.NativeGenusTwelveExistenceCoefficients
import FanoThreefolds.NativeGenusTwelveExistenceAvoidance
import FanoThreefolds.NativeGenusTwelveExistenceReferenceMinors

open AlgebraicGeometry MvPolynomial
open FanoThreefolds.PanelB (projectiveAvoidanceOpen mem_projectiveAvoidanceOpen_iff)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Existence
noncomputable section

variable (k : Type u) [Field k]

/-- Remove the proper image of the common zero locus of the three minors
on the projective plane of linear combinations. -/
def rankOpen : (Space k).Opens :=
  projectiveAvoidanceOpen (n := 2) (minorForm (universal k))

private theorem homogeneous (r : Fin 3) :
    ∃ d, (minorForm (universal k) r).IsHomogeneous d :=
  ⟨6,minor_homogeneous _ _⟩

theorem reference_rank [IsAlgClosed k] [CharZero k] :
    coefficientPoint k (referenceTuple k) (IsLocalRing.closedPoint k) ∈ rankOpen k := by
  let φ := eval₂Hom (algebraMap k k) (referenceTuple k)
  have point : coefficientPoint k (referenceTuple k) (IsLocalRing.closedPoint k) =
      (⟨RingHom.ker φ,RingHom.ker_isPrime _⟩ : PrimeSpectrum (MvPolynomial Index k)) := by
    change Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint k) =
      (⟨RingHom.ker φ,RingHom.ker_isPrime _⟩ : PrimeSpectrum (MvPolynomial Index k))
    have h := coeff_prime φ (RingHom.id k)
    rw [RingHom.id_comp] at h
    exact h
  have sectionLaw (a : k) : φ (C a) = a := eval₂Hom_C _ _ _
  have specializeRef : mapNet φ (universal k) = Reference.net k :=
    (specialize k (algebraMap k k) (referenceTuple k)).trans (netOf_referenceTuple k)
  rw [point]
  apply (mem_projectiveAvoidanceOpen_iff (n := 2) (minorForm (universal k))
    (homogeneous k) φ C sectionLaw).mpr
  intro t ht
  by_contra nt
  obtain ⟨r,nz⟩ := reference_minor t nt
  have eq := ht r
  rw [eval_minor,specializeRef] at eq
  exact nz eq

/-- Membership at a K-valued point controls combinations after every further
field extension K → E. Only the reference point uses a section of evaluation. -/
theorem admissible_of_mem {K : Type u} [Field K] [CharZero K] [Algebra k K] (a : Index → K)
    (mem : coefficientPoint k a (IsLocalRing.closedPoint K) ∈ rankOpen k) :
    Admissible (netOf a) := by
  refine ⟨diagonal_zero a,skew a,?_⟩
  intro E _ _ _ t nt
  let charE : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let φ := eval₂Hom (algebraMap k K) a
  let ψ := algebraMap K E
  have mapped : mapNet (ψ.comp φ) (universal k) = mapNet ψ (netOf a) := by
    change mapNet ψ (mapNet φ (universal k)) = _
    exact congrArg (mapNet ψ) (specialize k (algebraMap k K) a)
  have nz : ∃ r, (block (combine (mapNet ψ (netOf a)) t) r).det ≠ 0 := by
    by_contra! vanish
    apply nt
    apply no_geometric_zero (minorForm (universal k)) (homogeneous k) φ ψ mem t
    intro r
    rw [eval_minor,mapped]
    exact vanish r
  obtain ⟨r,hr⟩ := nz
  exact rank_six _ (combine_skew (netOf a) (skew a) ψ t) r hr

end
end FanoThreefolds.PanelE.GenusTwelve.Existence
