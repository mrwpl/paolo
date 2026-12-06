import FanoThreefolds.PanelEResidualSmallAmplePrimitives
import FanoThreefolds.PanelEResidualSmallAmpleAscent
import FanoThreefolds.PanelEResidualSmallAmplePowerWords

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Ample (tensorPowModule tensorPowModuleAddIso tensorPowModuleOneIso)
open Stacks.AlgebraicGeometry.AffineOpenTensorSections (tensorMod)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

open ModelPower

variable {k : Type u} [Field k] {m n : ℕ} {d : Fin m → ℕ} {F : ∀ l, polyGrading k n (d l)}
  {K : Type v} [Field K] [Algebra k K]

private theorem comparableRatios (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
    (K : Type v) [Field K] [Algebra k K] (r : ℕ) (pos : 0 < r)
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d F)]
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d (extended d F K))] :
    ∃ (L : (atlasScheme d F).Modules) (M : (atlasScheme d (extended d F K)).Modules),
      L.IsQuasicoherent ∧ M.IsQuasicoherent ∧ Nonempty (Comparison d F K L M) ∧
      (Nonempty (L ≅ SheafOfModules.unit _) ↔ Nonempty (tensorPowModule _ (atlasAnticanonical d F) (r : ℤ) ≅
        smallAmpleHyperplane (atlasInclusion d F))) ∧
      (Nonempty (M ≅ SheafOfModules.unit _) ↔ Nonempty (tensorPowModule _ (atlasAnticanonical d (extended d F K))
        (r : ℤ) ≅ smallAmpleHyperplane (atlasInclusion d (extended d F K)))) := by
  cases r with
  | zero => omega
  | succ q =>
    let G := extended d F K
    let X := atlasScheme d F
    let A := atlasAnticanonical d F
    let B := atlasAnticanonical d G
    let j := atlasInclusion d F
    let H := smallAmpleHyperplane j
    let H' := smallAmpleHyperplane (atlasInclusion d G)
    letI := wordInv A q
    letI := wordInv B q
    letI := dualInv H
    letI := dualInv H'
    letI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule (word A q)
    letI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule (word B q)
    letI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule (dualSheaf H)
    letI := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule (dualSheaf H')
    let L := tensorMod (word A q) (dualSheaf H)
    let M := tensorMod (word B q) (dualSheaf H')
    letI := tensorInv (word A q) (dualSheaf H) (wordInv A q) (dualInv H)
    letI := tensorInv (word B q) (dualSheaf H') (wordInv B q) (dualInv H')
    exact ⟨L,M,Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L,
      Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule M,
      ⟨(wordChange (anticanonical d F K) q).tensor (dualHyperplane d F K)⟩,ratio_iff_power A H q,ratio_iff_power B H' q⟩

/-- A positive anticanonical power realizing the given projective embedding after
extension already realizes it on the original quotient. The fields can have
different universes. -/
theorem anticanonical_power_hyperplane_descends (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
    (K : Type v) [Field K] [Algebra k K] (r : ℕ) (pos : 0 < r)
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d F)]
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d (extended d F K))]
    [IsIntegral (atlasScheme d (extended d F K))] [UniversallyClosed (atlasStructure d (extended d F K))]
    (power : tensorPowModule _ (atlasAnticanonical d (extended d F K)) (r : ℤ) ≅
      smallAmpleHyperplane (atlasInclusion d (extended d F K))) :
    Nonempty (tensorPowModule _ (atlasAnticanonical d F) (r : ℤ) ≅ smallAmpleHyperplane (atlasInclusion d F)) ∧
      Scheme.Modules.IsAmple (atlasScheme d F) (atlasAnticanonical d F) := by
  obtain ⟨L,M,hL,_,⟨C⟩,low,high⟩ := comparableRatios d F K r pos
  letI := hL
  obtain ⟨p⟩ := high.mpr ⟨power⟩
  obtain ⟨e⟩ := low.mp (C.trivial p)
  exact ⟨⟨e⟩,smallAmple_of_hyperplanePower _ _ r pos e⟩

/-- Extending the coefficient field also extends the given polarization. The
upper affine generators glue because they are restrictions of one extended section. -/
theorem anticanonical_power_hyperplane_ascends (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
    (K : Type v) [Field K] [Algebra k K] (r : ℕ) (pos : 0 < r)
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d F)]
    [Stacks.Ample.IsInvertibleModule _ (atlasAnticanonical d (extended d F K))]
    (power : tensorPowModule _ (atlasAnticanonical d F) (r : ℤ) ≅ smallAmpleHyperplane (atlasInclusion d F)) :
    Nonempty (tensorPowModule _ (atlasAnticanonical d (extended d F K)) (r : ℤ) ≅
      smallAmpleHyperplane (atlasInclusion d (extended d F K))) ∧
      Scheme.Modules.IsAmple (atlasScheme d (extended d F K)) (atlasAnticanonical d (extended d F K)) := by
  obtain ⟨L,M,_,hM,⟨C⟩,low,high⟩ := comparableRatios d F K r pos
  letI := hM
  obtain ⟨p⟩ := low.mpr ⟨power⟩
  obtain ⟨e⟩ := high.mp (C.trivial_ascends p)
  exact ⟨⟨e⟩,smallAmple_of_hyperplanePower _ _ r pos e⟩

end FanoThreefolds.PanelE.SmallAmpleAtlas
