import FanoThreefolds.NativeGenusBoundVolumeTwenty
import FanoThreefolds.NativeGenusBoundInnerProjection
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Induction on the number of sections by inner point projection.
A minimal failure of the stronger bound must have smooth image on
every ratio chart and all its conormals are represented by quadrics. -/

open Module AlgebraicGeometry CategoryTheory
universe u v w z

namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Products Point

noncomputable section
variable {k : Type u} [Field k]
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]

def subproducts (μ : V →ₗ[k] V →ₗ[k] W) (U : Submodule k V) :
    U →ₗ[k] U →ₗ[k] pairSpace μ U where
  toFun x := ((μ x).comp U.subtype).codRestrict _ (pair_mem μ U x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change μ (x.val + y.val) z = μ x z + μ y z
    rw [map_add,LinearMap.add_apply]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change μ (a • x.val) z = a • μ x z
    rw [map_smul,LinearMap.smul_apply]

theorem subproducts_identity (μ : V →ₗ[k] V →ₗ[k] W) (U : Submodule k V)
    (prim : ProductIdentity μ) : ProductIdentity (subproducts μ U) := by
  intro a b c d eq L
  obtain ⟨F,rfl⟩ := L.exists_extend
  exact prim a b c d (congrArg (pairSpace μ U).subtype eq) F

variable [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}} {n : ℕ}
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)

theorem subproducts_realized (μ : V →ₗ[k] V →ₗ[k] W) (U : Submodule k V)
    (real : Realized s dy μ) : Realized s dy (subproducts μ U) := by
  obtain ⟨R,T,iR,iT,prod⟩ := real
  exact ⟨R.comp U.subtype,T.comp (pairSpace μ U).subtype,iR.comp Subtype.val_injective,
    iT.comp Subtype.val_injective,fun x y => prod x y⟩

variable [FiniteDimensional k V] [FiniteDimensional k W]

theorem inner_projection (v : LowGenus.AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (μ : V →ₗ[k] V →ₗ[k] W) (real : Realized s dy μ) (size : 5 ≤ finrank k V) :
    ∃ U : Submodule k V, finrank k U + 1 = finrank k V ∧
      finrank k (pairSpace μ U) + 4 ≤ finrank k W := by
  let b := finBasis k V
  let i : Fin (finrank k V) := ⟨0,by omega⟩
  obtain ⟨A,c,a,r,T,idom,_,_,prod,one,big⟩ := product_coordinates s dy v large μ real size b i
  letI : CommRing A := c
  letI : Algebra k A := a
  letI : IsDomain A := idom
  let B := imageRing r b
  letI : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨_,_,m,hm,⟨e⟩,_⟩ := Projection.exists_smooth_point k B
  letI := hm
  obtain ⟨codim,drop,_⟩ := projection_bound μ r T prod b (b i) one big m e
  exact ⟨_,codim,drop⟩

private theorem first_bound_at (v : LowGenus.AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n) (d : ℕ) :
    ∀ {D : Type v} [AddCommGroup D] [Module k D] [FiniteDimensional k D]
      {F : Type w} [AddCommGroup F] [Module k F] [FiniteDimensional k F]
      (μ : D →ₗ[k] D →ₗ[k] F), ProductIdentity μ → Realized s dy μ →
        finrank k D = d + 6 → 4 * finrank k D ≤ finrank k F + 5 := by
  induction d with
  | zero =>
    intro D _ _ _ F _ _ _ μ prim real size
    have low := six_bound s dy v large μ prim real (by omega)
    omega
  | succ d ih =>
    intro D _ _ _ F _ _ _ μ prim real size
    obtain ⟨U,codim,drop⟩ := inner_projection s dy v large μ real (by omega)
    have low := ih (subproducts μ U) (subproducts_identity μ U prim)
      (subproducts_realized s dy μ U real) (by omega)
    omega

/-- For every subsystem of dimension at least six the target has
dimension at least four times the dimension of the subsystem minus five. -/
theorem first_bound (v : LowGenus.AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (μ : V →ₗ[k] V →ₗ[k] W) (prim : ProductIdentity μ) (real : Realized s dy μ)
    (size : 6 ≤ finrank k V) : 4 * finrank k V ≤ finrank k W + 5 :=
  first_bound_at s dy v large (finrank k V - 6) μ prim real (by omega)

/-- Restrictions in this condition are to the actual product span,
so extraneous unused vectors in the original target cannot help. -/
def Critical (μ : V →ₗ[k] V →ₗ[k] W) : Prop :=
  8 ≤ finrank k V ∧ finrank k W + 12 < 5 * finrank k V ∧
    ∀ U : Submodule k V, 5 ≤ finrank k U → finrank k U < finrank k V →
      5 * finrank k U ≤ finrank k (pairSpace μ U) + 12

section Minimal
variable {A : Type z} [CommRing A] [Algebra k A] [IsDomain A] {ι : Type*} [Finite ι]
    (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ)
    (r : V →ₗ[k] A) (T : W →ₗ[k] A) (prod : ∀ x y, T (μ x y) = r x * r y)
    (b : Basis ι k V) (u : V) (one : r u = 1) (big : 3 ≤ ringKrullDim (imageRing r b))

include crit prod one big in
theorem critical_point (m : Ideal (imageRing r b)) [m.IsMaximal]
    (e : (imageRing r b ⧸ m) ≃ₐ[k] k) :
    let U := LinearMap.ker (mark r b m e)
    IsRegularLocalRing (Localization.AtPrime m) ∧
      ∀ x, imageForms r b x ∈ m^2 → μ u x ∈ pairSpace μ U := by
  obtain ⟨codim,_,test⟩ := projection_bound μ r T prod b u one big m e
  obtain ⟨size,small,lower⟩ := crit
  have low := lower (LinearMap.ker (mark r b m e)) (by omega) (by omega)
  exact test (by omega)

include crit prod one big in
theorem critical_smooth : Algebra.Smooth k (imageRing r b) := by
  let B := imageRing r b
  letI : Algebra.FiniteType k B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  letI : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun p => ?_),inferInstance⟩
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  letI : m.IsMaximal := hm
  let e : k ≃ₐ[k] B ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
    ⟨(algebraMap k (B ⧸ m)).injective,residue_algebraMap_surjective k B m⟩
  have reg : IsRegularLocalRing (Localization.AtPrime m) :=
    (critical_point μ crit r T prod b u one big m e.symm).1
  have iff : IsRegularLocalRing (Localization.AtPrime m) ↔ Algebra.IsSmoothAt k m :=
    (Algebra.isSmoothAt_tfae_of_isAlgClosed (k:=k) m (Localization.AtPrime m)).out 1 5
  let x : PrimeSpectrum B := ⟨m,hm.isPrime⟩
  have spec : Specializes p x := (PrimeSpectrum.le_iff_specializes p x).mp le
  exact spec.mem_open (Algebra.isOpen_smoothLocus (R:=k) (A:=B)) (iff.mp reg)

end Minimal

/-- An induction principle leaving only minimal failures in dimensions
at least eight. Its premise ranges over systems on the same threefold. -/
theorem five_bound_of_no_critical (v : LowGenus.AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (exclude : ∀ {D : Type v} [AddCommGroup D] [Module k D] [FiniteDimensional k D]
      {F : Type w} [AddCommGroup F] [Module k F] [FiniteDimensional k F]
      (μ : D →ₗ[k] D →ₗ[k] F), ProductIdentity μ → Realized s dy μ → Critical μ → False)
    (μ : V →ₗ[k] V →ₗ[k] W) (prim : ProductIdentity μ) (real : Realized s dy μ)
    (size : 5 ≤ finrank k V) : 5 * finrank k V ≤ finrank k W + 12 := by
  suffices go : ∀ d : ℕ, ∀ {D : Type v} [AddCommGroup D] [Module k D] [FiniteDimensional k D]
      {F : Type w} [AddCommGroup F] [Module k F] [FiniteDimensional k F]
      (ν : D →ₗ[k] D →ₗ[k] F), ProductIdentity ν → Realized s dy ν → finrank k D = d →
        5 ≤ d → 5 * finrank k D ≤ finrank k F + 12 from
    go _ μ prim real rfl size
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro D _ _ _ F _ _ _ ν prim' real' dim enough
    by_contra! small
    have eight : 8 ≤ finrank k D := by
      by_cases six : 6 ≤ finrank k D
      · have low := first_bound s dy v large ν prim' real' six
        omega
      · obtain ⟨R,T,_,iT,prod⟩ := real'
        letI := PanelG.threefoldAnticanonicalInvertible s dy
        have symm (x y) : ν x y = ν y x := iT
          ((prod x y).trans ((productMap_comm s (sheafDual (canonicalBundle s))
            (R x) (R y)).trans (prod y x).symm))
        have low := product_rank ν symm prim' (by omega)
        omega
    refine exclude ν prim' real' ⟨eight,small,?_⟩
    intro U pos less
    exact ih (finrank k U) (by omega) (subproducts ν U) (subproducts_identity ν U prim')
      (subproducts_realized s dy ν U real') rfl pos

end
end FanoThreefolds.PanelE.GenusBound.Ratio
