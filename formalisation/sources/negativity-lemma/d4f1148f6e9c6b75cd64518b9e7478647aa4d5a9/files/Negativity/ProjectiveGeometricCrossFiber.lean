import Negativity.ProjectiveGeometricFiberSum

/-! The two genuine geometric fiber sums for a finite map to `P¹ₖ`.
The local multiplicities are scheme-theoretic quotient lengths. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance {k : Type u} [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The zero-fiber weighted length, indexed by actual geometric source
points rather than by prime ideals of an affine presentation. -/
def geometricZeroFiberWeightedLength
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (sC : C ⟶ Spec (.of k)) : ℕ := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let V := f ⁻¹ᵁ T
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 0
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
    (f.appLE T V le_rfl).hom.toAlgebra
  letI : Module.Finite Γ(projectiveLine k, T) Γ(C, V) :=
    (RingHom.finite_algebraMap).mp (by
      change (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite
      rw [Scheme.Hom.appLE_eq_app]
      exact finiteMap_projectiveChart_ring_finite f 0)
  let p := (hT.primeIdealOf (projectiveZeroPoint k)).asIdeal
  let E := affineChart_primesOverEquivFiber f T hT V hV le_rfl
    (projectiveZeroPoint k)
  letI : Fintype (p.primesOver Γ(C, V)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := Γ(C, V)) p).fintype
  letI : Fintype {x : V // f x.1 =
      (projectiveZeroPoint k : projectiveLine k)} := Fintype.ofEquiv _ E
  exact ∑ x : {x : V // f x.1 =
      (projectiveZeroPoint k : projectiveLine k)},
    (Module.length (Localization.AtPrime (E.symm x).1)
      (Localization.AtPrime (E.symm x).1 ⧸
        p.map (algebraMap Γ(projectiveLine k, T)
          (Localization.AtPrime (E.symm x).1)))).toNat *
      sC.residueDegree x.1

/-- The analogous geometric sum over the reciprocal-chart infinity
fiber. -/
def geometricInfinityFiberWeightedLength
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (sC : C ⟶ Spec (.of k)) : ℕ := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let V := f ⁻¹ᵁ T
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 1
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
    (f.appLE T V le_rfl).hom.toAlgebra
  letI : Module.Finite Γ(projectiveLine k, T) Γ(C, V) :=
    (RingHom.finite_algebraMap).mp (by
      change (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite
      rw [Scheme.Hom.appLE_eq_app]
      exact finiteMap_projectiveChart_ring_finite f 1)
  let p := (hT.primeIdealOf (projectiveInfinityPoint k)).asIdeal
  let E := affineChart_primesOverEquivFiber f T hT V hV le_rfl
    (projectiveInfinityPoint k)
  letI : Fintype (p.primesOver Γ(C, V)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := Γ(C, V)) p).fintype
  letI : Fintype {x : V // f x.1 =
      (projectiveInfinityPoint k : projectiveLine k)} := Fintype.ofEquiv _ E
  exact ∑ x : {x : V // f x.1 =
      (projectiveInfinityPoint k : projectiveLine k)},
    (Module.length (Localization.AtPrime (E.symm x).1)
      (Localization.AtPrime (E.symm x).1 ⧸
        p.map (algebraMap Γ(projectiveLine k, T)
          (Localization.AtPrime (E.symm x).1)))).toNat *
      sC.residueDegree x.1

theorem geometricZeroFiberWeightedLength_eq_primeSum
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (sC : C ⟶ Spec (.of k))
    (hbase : f ≫ projectiveLineStructureMap k = sC) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let V := f ⁻¹ᵁ T
    let hT : IsAffineOpen T := by
      exact Proj.isAffineOpen_basicOpen (standardGrading k)
        (MvPolynomial.X 0) (X_mem_one 0) (by decide)
    letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
      (f.appLE T V le_rfl).hom.toAlgebra
    letI : Module.Finite Γ(projectiveLine k, T) Γ(C, V) :=
      (RingHom.finite_algebraMap).mp (by
        change (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite
        rw [Scheme.Hom.appLE_eq_app]
        exact finiteMap_projectiveChart_ring_finite f 0)
    let p := (hT.primeIdealOf (projectiveZeroPoint k)).asIdeal
    letI : Fintype (p.primesOver Γ(C, V)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := Γ(C, V)) p).fintype
    geometricZeroFiberWeightedLength f sC =
      ∑ q : p.primesOver Γ(C, V),
        (Module.length (Localization.AtPrime q.1)
          (Localization.AtPrime q.1 ⧸
            p.map (algebraMap Γ(projectiveLine k, T)
              (Localization.AtPrime q.1)))).toNat *
          q.1.inertiaDeg Γ(projectiveLine k, T) := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let V := f ⁻¹ᵁ T
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 0
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
    (f.appLE T V le_rfl).hom.toAlgebra
  letI : Module.Finite Γ(projectiveLine k, T) Γ(C, V) :=
    (RingHom.finite_algebraMap).mp (by
      change (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite
      rw [Scheme.Hom.appLE_eq_app]
      exact finiteMap_projectiveChart_ring_finite f 0)
  let p := (hT.primeIdealOf (projectiveZeroPoint k)).asIdeal
  letI : Fintype (p.primesOver Γ(C, V)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := Γ(C, V)) p).fintype
  unfold geometricZeroFiberWeightedLength
  exact (zeroFiber_inertiaSum_eq_residueDegreeSum C sC f hbase hT
    (projectiveZeroPoint k) (projectiveZeroPoint_primeIdeal k) V hV le_rfl
    (Algebra.QuasiFinite.finite_primesOver (S := Γ(C, V)) p)
    (fun q =>
      (Module.length (Localization.AtPrime q.1)
        (Localization.AtPrime q.1 ⧸
          p.map (algebraMap Γ(projectiveLine k, T)
            (Localization.AtPrime q.1)))).toNat)).symm

theorem geometricInfinityFiberWeightedLength_eq_primeSum
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (sC : C ⟶ Spec (.of k))
    (hbase : f ≫ projectiveLineStructureMap k = sC) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let V := f ⁻¹ᵁ T
    let hT : IsAffineOpen T := by
      exact Proj.isAffineOpen_basicOpen (standardGrading k)
        (MvPolynomial.X 1) (X_mem_one 1) (by decide)
    letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
      (f.appLE T V le_rfl).hom.toAlgebra
    letI : Module.Finite Γ(projectiveLine k, T) Γ(C, V) :=
      (RingHom.finite_algebraMap).mp (by
        change (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite
        rw [Scheme.Hom.appLE_eq_app]
        exact finiteMap_projectiveChart_ring_finite f 1)
    let p := (hT.primeIdealOf (projectiveInfinityPoint k)).asIdeal
    letI : Fintype (p.primesOver Γ(C, V)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := Γ(C, V)) p).fintype
    geometricInfinityFiberWeightedLength f sC =
      ∑ q : p.primesOver Γ(C, V),
        (Module.length (Localization.AtPrime q.1)
          (Localization.AtPrime q.1 ⧸
            p.map (algebraMap Γ(projectiveLine k, T)
              (Localization.AtPrime q.1)))).toNat *
          q.1.inertiaDeg Γ(projectiveLine k, T) := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let V := f ⁻¹ᵁ T
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 1
  letI : Algebra Γ(projectiveLine k, T) Γ(C, V) :=
    (f.appLE T V le_rfl).hom.toAlgebra
  letI : Module.Finite Γ(projectiveLine k, T) Γ(C, V) :=
    (RingHom.finite_algebraMap).mp (by
      change (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite
      rw [Scheme.Hom.appLE_eq_app]
      exact finiteMap_projectiveChart_ring_finite f 1)
  let p := (hT.primeIdealOf (projectiveInfinityPoint k)).asIdeal
  letI : Fintype (p.primesOver Γ(C, V)) :=
    (Algebra.QuasiFinite.finite_primesOver (S := Γ(C, V)) p).fintype
  unfold geometricInfinityFiberWeightedLength
  exact (infinityFiber_inertiaSum_eq_residueDegreeSum C sC f hbase hT
    (projectiveInfinityPoint k) (projectiveInfinityPoint_primeIdeal k) V hV le_rfl
    (Algebra.QuasiFinite.finite_primesOver (S := Γ(C, V)) p)
    (fun q =>
      (Module.length (Localization.AtPrime q.1)
        (Localization.AtPrime q.1 ⧸
          p.map (algebraMap Γ(projectiveLine k, T)
            (Localization.AtPrime q.1)))).toNat)).symm


end Negativity
