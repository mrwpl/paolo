import Negativity.NormalizationFiniteLocalGeometricFiber

/-! Remove the affine-chart choice from the identification of local algebraic
normalization branches with geometric points of intrinsic normalization. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- All normalization points over a point in an affine open automatically lie
in the normalization preimage of that open. -/
def normalizationFiberOpenEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (x : U) :
    let f := normalizeMap C
    let V := f ⁻¹ᵁ U
    {y : V // f y.1 = x.1} ≃
      {y : normalizeScheme C // f y = x.1} where
  toFun y := ⟨y.1.1, y.2⟩
  invFun y :=
    ⟨⟨y.1, by
      change (normalizeMap C) y.1 ∈ U
      rw [y.2]
      exact x.2⟩, y.2⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

/-- Chart-free identification of branches of the local integral closure
with actual points of the intrinsic normalization above any point. -/
def normalizationLocalBranchesEquivGlobal
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (x : C) :
    let R := C.presheaf.stalk x
    let K := C.functionField
    let B := integralClosure R K
    let f := normalizeMap C
    {q : PrimeSpectrum B //
      PrimeSpectrum.comap (algebraMap R B) q = IsLocalRing.closedPoint R} ≃
      {y : normalizeScheme C // f y = x} := by
  let U : C.Opens := (C.affineCover.f (C.affineCover.idx x)).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (C.affineCover.f _)
  have hx : x ∈ U := C.affineCover.covers x
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  exact (normalizationLocalBranchesEquiv C U hU ⟨x, hx⟩).trans
    (normalizationFiberOpenEquiv C U ⟨x, hx⟩)

end Negativity
