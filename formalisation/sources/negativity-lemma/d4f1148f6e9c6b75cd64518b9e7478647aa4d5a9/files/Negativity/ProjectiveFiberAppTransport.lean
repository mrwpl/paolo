import Negativity.ProjectiveGeometricCrossFiber

/-! Package a finite affine fiber sum with its section-ring map as an explicit
argument. This permits transport between `appLE` and `app` without rewriting
inside the dependent type of primes over an ideal. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- A finite affine fiber sum in which the ring map is explicit, so equality
of ring maps transports all dependent prime and localization data at once. -/
def weightedAffineFiberSum
    (R S : Type u) [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.Finite) (p : Ideal R) [p.IsPrime] : ℕ := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module.Finite R S := (RingHom.finite_algebraMap).mp hφ
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  exact ∑ q : p.primesOver S,
    (Module.length (Localization.AtPrime q.1)
      (Localization.AtPrime q.1 ⧸
        p.map (algebraMap R (Localization.AtPrime q.1)))).toNat *
      q.1.inertiaDeg R

theorem weightedAffineFiberSum_congr
    (R S : Type u) [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (hφ : φ.Finite) (hψ : ψ.Finite)
    (p : Ideal R) [p.IsPrime] (e : φ = ψ) :
    weightedAffineFiberSum R S φ hφ p =
      weightedAffineFiberSum R S ψ hψ p := by
  subst ψ
  rfl

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

theorem geometricZeroFiberWeightedLength_eq_weightedAffineFiberSum
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (sC : C ⟶ Spec (.of k))
    (hbase : f ≫ projectiveLineStructureMap k = sC) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let hT : IsAffineOpen T :=
      Proj.isAffineOpen_basicOpen (standardGrading k)
        (MvPolynomial.X 0) (X_mem_one 0) (by decide)
    let p := (hT.primeIdealOf (projectiveZeroPoint k)).asIdeal
    geometricZeroFiberWeightedLength f sC =
      weightedAffineFiberSum Γ(projectiveLine k, T) Γ(C, f ⁻¹ᵁ T)
        (f.app T).hom (finiteMap_projectiveChart_ring_finite f 0) p := by
  rw [geometricZeroFiberWeightedLength_eq_primeSum f sC hbase]
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  let p := (hT.primeIdealOf (projectiveZeroPoint k)).asIdeal
  have hfinite : (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite := by
    rw [Scheme.Hom.appLE_eq_app]
    exact finiteMap_projectiveChart_ring_finite f 0
  change weightedAffineFiberSum Γ(projectiveLine k, T) Γ(C, f ⁻¹ᵁ T)
      (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom hfinite p =
    weightedAffineFiberSum Γ(projectiveLine k, T) Γ(C, f ⁻¹ᵁ T)
      (f.app T).hom (finiteMap_projectiveChart_ring_finite f 0) p
  have hmap : (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom = (f.app T).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app f)
  exact weightedAffineFiberSum_congr _ _ _ _ hfinite _ p hmap

theorem geometricInfinityFiberWeightedLength_eq_weightedAffineFiberSum
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (sC : C ⟶ Spec (.of k))
    (hbase : f ≫ projectiveLineStructureMap k = sC) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let hT : IsAffineOpen T :=
      Proj.isAffineOpen_basicOpen (standardGrading k)
        (MvPolynomial.X 1) (X_mem_one 1) (by decide)
    let p := (hT.primeIdealOf (projectiveInfinityPoint k)).asIdeal
    geometricInfinityFiberWeightedLength f sC =
      weightedAffineFiberSum Γ(projectiveLine k, T) Γ(C, f ⁻¹ᵁ T)
        (f.app T).hom (finiteMap_projectiveChart_ring_finite f 1) p := by
  rw [geometricInfinityFiberWeightedLength_eq_primeSum f sC hbase]
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  let p := (hT.primeIdealOf (projectiveInfinityPoint k)).asIdeal
  have hfinite : (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite := by
    rw [Scheme.Hom.appLE_eq_app]
    exact finiteMap_projectiveChart_ring_finite f 1
  change weightedAffineFiberSum Γ(projectiveLine k, T) Γ(C, f ⁻¹ᵁ T)
      (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom hfinite p =
    weightedAffineFiberSum Γ(projectiveLine k, T) Γ(C, f ⁻¹ᵁ T)
      (f.app T).hom (finiteMap_projectiveChart_ring_finite f 1) p
  have hmap : (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom = (f.app T).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app f)
  exact weightedAffineFiberSum_congr _ _ _ _ hfinite _ p hmap

/-- The weighted sums of scheme-theoretic local fiber lengths at the genuine
geometric zero and infinity fibers coincide. -/
theorem finiteDominant_projectiveLine_geometric_zero_infinity_lengths_eq
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f (genericPoint C) = genericPoint (projectiveLine k))
    (sC : C ⟶ Spec (.of k))
    (hbase : f ≫ projectiveLineStructureMap k = sC) :
    geometricZeroFiberWeightedLength f sC =
      geometricInfinityFiberWeightedLength f sC := by
  rw [geometricZeroFiberWeightedLength_eq_weightedAffineFiberSum f sC hbase,
    geometricInfinityFiberWeightedLength_eq_weightedAffineFiberSum f sC hbase]
  let T₀ := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let T₁ := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let hT₀ : IsAffineOpen T₀ :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  let hT₁ : IsAffineOpen T₁ :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  let p₀ := (hT₀.primeIdealOf (projectiveZeroPoint k)).asIdeal
  let p₁ := (hT₁.primeIdealOf (projectiveInfinityPoint k)).asIdeal
  simpa only [weightedAffineFiberSum] using
    (finiteDominant_projectiveLine_two_weighted_fibers_eq f hmap
      0 1 p₀ p₁)

end Negativity
