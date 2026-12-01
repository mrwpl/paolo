import Negativity.AffineFiberSum

/-! The geometric zero and infinity points in the genuine standard
affine charts of the Proj projective line. -/

noncomputable section

open AlgebraicGeometry Order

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

/-- The point zero in the first standard Proj chart, defined by the
proved affine-open equivalence and the evaluation-at-zero prime. -/
def projectiveZeroPoint (k : Type u) [Field k] :
    Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  exact hT.isoSpec.inv ⟨projectiveZeroIdeal k, inferInstance⟩

theorem projectiveZeroPoint_primeIdeal
    (k : Type u) [Field k] :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let hT : IsAffineOpen T :=
      Proj.isAffineOpen_basicOpen (standardGrading k)
        (MvPolynomial.X 0) (X_mem_one 0) (by decide)
    (hT.primeIdealOf (projectiveZeroPoint k)).asIdeal =
      projectiveZeroIdeal k := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  let z : PrimeSpectrum Γ(projectiveLine k, T) :=
    ⟨projectiveZeroIdeal k, inferInstance⟩
  have hz : hT.isoSpec.hom (hT.isoSpec.inv z) = z := by
    have hw := congrArg (fun g : Spec Γ(projectiveLine k, T) ⟶
      Spec Γ(projectiveLine k, T) => g z) hT.isoSpec.inv_hom_id
    change hT.isoSpec.hom (hT.isoSpec.inv z) = z at hw
    exact hw
  change (hT.isoSpec.hom (hT.isoSpec.inv z)).asIdeal =
    projectiveZeroIdeal k
  exact congrArg PrimeSpectrum.asIdeal hz

/-- The infinity point in the reciprocal Proj chart. -/
def projectiveInfinityPoint (k : Type u) [Field k] :
    Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  exact hT.isoSpec.inv ⟨projectiveInfinityIdeal k, inferInstance⟩

theorem projectiveInfinityPoint_primeIdeal
    (k : Type u) [Field k] :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let hT : IsAffineOpen T :=
      Proj.isAffineOpen_basicOpen (standardGrading k)
        (MvPolynomial.X 1) (X_mem_one 1) (by decide)
    (hT.primeIdealOf (projectiveInfinityPoint k)).asIdeal =
      projectiveInfinityIdeal k := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  let z : PrimeSpectrum Γ(projectiveLine k, T) :=
    ⟨projectiveInfinityIdeal k, inferInstance⟩
  have hz : hT.isoSpec.hom (hT.isoSpec.inv z) = z := by
    have hw := congrArg (fun g : Spec Γ(projectiveLine k, T) ⟶
      Spec Γ(projectiveLine k, T) => g z) hT.isoSpec.inv_hom_id
    change hT.isoSpec.hom (hT.isoSpec.inv z) = z at hw
    exact hw
  change (hT.isoSpec.hom (hT.isoSpec.inv z)).asIdeal =
    projectiveInfinityIdeal k
  exact congrArg PrimeSpectrum.asIdeal hz

theorem projectiveZeroPoint_ne_genericPoint
    (k : Type u) [Field k] :
    (projectiveZeroPoint k : projectiveLine k) ≠
      genericPoint (projectiveLine k) := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  apply affinePoint_ne_genericPoint_of_prime_ne_bot
    (projectiveLine k) T hT (projectiveZeroPoint k)
  rw [projectiveZeroPoint_primeIdeal]
  exact projectiveZeroIdeal_ne_bot k

theorem projectiveInfinityPoint_ne_genericPoint
    (k : Type u) [Field k] :
    (projectiveInfinityPoint k : projectiveLine k) ≠
      genericPoint (projectiveLine k) := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  apply affinePoint_ne_genericPoint_of_prime_ne_bot
    (projectiveLine k) T hT (projectiveInfinityPoint k)
  rw [projectiveInfinityPoint_primeIdeal]
  exact projectiveInfinityIdeal_ne_bot k

theorem coheight_eq_one_of_projectiveZeroFiber
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (hC : Order.krullDim C = 1)
    (f : C ⟶ projectiveLine k)
    (hgeneric : f (genericPoint C) = genericPoint (projectiveLine k))
    (x : C) (hx : f x = (projectiveZeroPoint k : projectiveLine k)) :
    coheight x = 1 := by
  apply coheight_eq_one_of_fiber_nongeneric hC f hgeneric x
  rw [hx]
  exact projectiveZeroPoint_ne_genericPoint k

theorem coheight_eq_one_of_projectiveInfinityFiber
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (hC : Order.krullDim C = 1)
    (f : C ⟶ projectiveLine k)
    (hgeneric : f (genericPoint C) = genericPoint (projectiveLine k))
    (x : C) (hx : f x = (projectiveInfinityPoint k : projectiveLine k)) :
    coheight x = 1 := by
  apply coheight_eq_one_of_fiber_nongeneric hC f hgeneric x
  rw [hx]
  exact projectiveInfinityPoint_ne_genericPoint k

theorem projectiveZeroFiber_finite
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f] :
    Finite {x : f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 0) //
        f x.1 = (projectiveZeroPoint k : projectiveLine k)} := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 0) (X_mem_one 0) (by decide)
  let V := f ⁻¹ᵁ T
  let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 0
  apply affineChart_fiber_finite_of_finiteRingMap f T hT V hV le_rfl
    (projectiveZeroPoint k)
  change (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite
  rw [Scheme.Hom.appLE_eq_app]
  exact finiteMap_projectiveChart_ring_finite f 0

theorem projectiveInfinityFiber_finite
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f] :
    Finite {x : f ⁻¹ᵁ
      Proj.basicOpen (standardGrading k) (MvPolynomial.X 1) //
        f x.1 = (projectiveInfinityPoint k : projectiveLine k)} := by
  let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
  let hT : IsAffineOpen T :=
    Proj.isAffineOpen_basicOpen (standardGrading k)
      (MvPolynomial.X 1) (X_mem_one 1) (by decide)
  let V := f ⁻¹ᵁ T
  let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 1
  apply affineChart_fiber_finite_of_finiteRingMap f T hT V hV le_rfl
    (projectiveInfinityPoint k)
  change (f.appLE T (f ⁻¹ᵁ T) le_rfl).hom.Finite
  rw [Scheme.Hom.appLE_eq_app]
  exact finiteMap_projectiveChart_ring_finite f 1

end Negativity
