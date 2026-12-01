import Negativity.ProjectiveGeometricCrossFiber

/-! Local quotient-length sums on a finite geometric fiber, with the
source open an explicit argument. -/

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

/-- Sum of actual local scheme-theoretic fiber lengths, weighted by the
structural residue degree, indexed by points of a source open. -/
def geometricFiberLocalLength
    {k : Type u} [Field k] {C Y : Scheme.{u}}
    (f : C ⟶ Y) (sC : C ⟶ Spec (.of k))
    (T : Y.Opens) (V : C.Opens) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ T) (y : T)
    (p : Ideal Γ(Y, T))
    (hfinite : Finite {x : V // f x.1 = y.1}) : ℕ := by
  letI : Algebra Γ(Y, T) Γ(C, V) := (f.appLE T V e).hom.toAlgebra
  letI : Fintype {x : V // f x.1 = y.1} := Fintype.ofFinite _
  exact ∑ x : {x : V // f x.1 = y.1},
    (Module.length (Localization.AtPrime (hV.primeIdealOf x.1).asIdeal)
      (Localization.AtPrime (hV.primeIdealOf x.1).asIdeal ⧸
        p.map (algebraMap Γ(Y, T)
          (Localization.AtPrime (hV.primeIdealOf x.1).asIdeal)))).toNat *
      sC.residueDegree x.1

theorem geometricFiberLocalLength_congr_open
    {k : Type u} [Field k] {C Y : Scheme.{u}}
    (f : C ⟶ Y) (sC : C ⟶ Spec (.of k))
    (T : Y.Opens) (V W : C.Opens)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (eV : V ≤ f ⁻¹ᵁ T) (eW : W ≤ f ⁻¹ᵁ T)
    (y : T) (p : Ideal Γ(Y, T))
    (hfiniteV : Finite {x : V // f x.1 = y.1})
    (hfiniteW : Finite {x : W // f x.1 = y.1})
    (hVW : V = W) :
    geometricFiberLocalLength f sC T V hV eV y p hfiniteV =
      geometricFiberLocalLength f sC T W hW eW y p hfiniteW := by
  subst W
  rfl

theorem geometricZeroFiberWeightedLength_eq_geometricFiberLocalLength
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (sC : C ⟶ Spec (.of k)) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 0)
    let V := f ⁻¹ᵁ T
    let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 0
    let hT : IsAffineOpen T :=
      Proj.isAffineOpen_basicOpen (standardGrading k)
        (MvPolynomial.X 0) (X_mem_one 0) (by decide)
    geometricZeroFiberWeightedLength f sC =
      geometricFiberLocalLength f sC T V hV le_rfl
        (projectiveZeroPoint k) (projectiveZeroIdeal k)
        (projectiveZeroFiber_finite f) := by
  rw [← projectiveZeroPoint_primeIdeal k]
  unfold geometricZeroFiberWeightedLength geometricFiberLocalLength
  dsimp only
  apply Finset.sum_congr (by ext x; simp)
  intro x hx
  rfl

theorem geometricInfinityFiberWeightedLength_eq_geometricFiberLocalLength
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (sC : C ⟶ Spec (.of k)) :
    let T := Proj.basicOpen (standardGrading k) (MvPolynomial.X 1)
    let V := f ⁻¹ᵁ T
    let hV : IsAffineOpen V := finiteMap_projectiveChart_preimage_affine f 1
    let hT : IsAffineOpen T :=
      Proj.isAffineOpen_basicOpen (standardGrading k)
        (MvPolynomial.X 1) (X_mem_one 1) (by decide)
    geometricInfinityFiberWeightedLength f sC =
      geometricFiberLocalLength f sC T V hV le_rfl
        (projectiveInfinityPoint k) (projectiveInfinityIdeal k)
        (projectiveInfinityFiber_finite f) := by
  rw [← projectiveInfinityPoint_primeIdeal k]
  unfold geometricInfinityFiberWeightedLength geometricFiberLocalLength
  dsimp only
  apply Finset.sum_congr (by ext x; simp)
  intro x hx
  rfl

end Negativity
