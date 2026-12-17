import FanoThreefolds.PanelEPointProjAtlasTransitions
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MvPolynomial
open Stacks.ProjectiveChart Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- Scalar extension of a principal localization. The given presentations of the two
localizations may be different and their rings may live in different universes. -/
theorem exists_localizedScalarExtension {A B A' B' : Type*}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra K A'] [Algebra K B'] [Algebra A' B'] [IsScalarTower K A' B']
    (x : A) (x' : A') [IsLocalization.Away x B] [IsLocalization.Away x' B']
    (e : K ⊗[k] A ≃ₐ[K] A') (hx : e (1 ⊗ₜ[k] x) = x') :
    ∃ E : K ⊗[k] B ≃ₐ[K] B', ∀ c a,
      E (c ⊗ₜ[k] algebraMap A B a) = algebraMap A' B' (e (c ⊗ₜ[k] a)) := by
  let T := K ⊗[k] A
  let L := Localization.Away ((1 : K) ⊗ₜ[k] x)
  let s := IsLocalization.Away.tensorProductEquivTMulRight k K x B
  have powers : (Submonoid.powers ((1 : K) ⊗ₜ[k] x)).map e.toRingEquiv.toMonoidHom =
      Submonoid.powers x' := by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers hx
  let z := IsLocalization.ringEquivOfRingEquiv L B' e.toRingEquiv powers
  have h (a : T) : z (algebraMap T L a) = algebraMap A' B' (e a) :=
    IsLocalization.ringEquivOfRingEquiv_eq (S := L) (Q := B') (j := e.toRingEquiv) powers a
  let zA : L ≃ₐ[K] B' := { z with
    commutes' := fun c => by
      change z (algebraMap K L c) = algebraMap K B' c
      calc
        _ = z (algebraMap T L (algebraMap K T c)) :=
          congrArg (fun p : L => z p) (IsScalarTower.algebraMap_apply K T L c)
        _ = algebraMap A' B' (e (algebraMap K T c)) := h (algebraMap K T c)
        _ = algebraMap A' B' (algebraMap K A' c) :=
          congrArg (fun p : A' => algebraMap A' B' p) (e.commutes c)
        _ = algebraMap K B' c := (IsScalarTower.algebraMap_apply K A' B' c).symm }
  refine ⟨s.trans zA, ?_⟩
  intro c a
  change z (s (c ⊗ₜ[k] algebraMap A B a)) = _
  have pure : s (c ⊗ₜ[k] algebraMap A B a) = algebraMap T L (c ⊗ₜ[k] a) :=
    IsLocalization.Away.tensorProductEquivTMulRight_tmul (R := k) (S := K) (A := A) x B c a
  exact (congrArg (fun p : L => z p) pure).trans (h (c ⊗ₜ[k] a))

attribute [local instance] chartAlgebra

variable {n m : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))

abbrev overlapSections (a b : Fin (n+1)) :=
  Γ(AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F)),
    intersectChart (quotientInclusion (equationsIdeal d F)) a b)

/-- The field action on an overlap is restriction of the action from its first chart.
`constant_transition` gives the identical action using its second chart. -/
def overlapAlgebra (a b : Fin (n+1)) : Algebra k (overlapSections d F a b) :=
  ((leftRes (quotientInclusion (equationsIdeal d F)) a b).comp
    (algebraMap k (chartSections d F a))).toAlgebra

attribute [local instance] overlapAlgebra

/-- A *single* scalar-extension isomorphism on the overlap commutes with both genuine
restriction morphisms. The proof uses the actual transition equations to compare the
two sides, so the second square carries information beyond existence of two independent
localizations. -/
theorem exists_overlapScalarExtension (K : Type v) [Field K] [Algebra k K] (a b : Fin (n+1)) :
    let G := extendForms d F (algebraMap k K)
    let j := quotientInclusion (equationsIdeal d F)
    let i := quotientInclusion (equationsIdeal d G)
    ∃ e : K ⊗[k] overlapSections d F a b ≃ₐ[K] overlapSections d G a b,
      (∀ p : chartSections d F a,
        e (1 ⊗ₜ[k] leftRes j a b p) = leftRes i a b (chartCoeffMap d F K a p)) ∧
      (∀ q : chartSections d F b,
        e (1 ⊗ₜ[k] rightRes j a b q) = rightRes i a b (chartCoeffMap d F K b q)) := by
  intro G j i
  let A := chartSections d F a
  let B := overlapSections d F a b
  let A' := chartSections d G a
  let B' := overlapSections d G a b
  letI : Algebra A B := (leftRes j a b).toAlgebra
  letI : Algebra A' B' := (leftRes i a b).toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K A' B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsLocalization.Away (coordRatio j a b) B := (overlap_localizations j a b).1
  letI : IsLocalization.Away (coordRatio i a b) B' := (overlap_localizations i a b).1
  obtain ⟨e, he⟩ := exists_localizedScalarExtension (B := B) (B' := B') (coordRatio j a b)
    (coordRatio i a b) (chartScalarExtension d F K a) (chartCoeffMap_ratio d F K a b)
  let f : B →+* B' := e.toRingHom.comp (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B).toRingHom
  have left (x : A) : f (leftRes j a b x) = leftRes i a b (chartCoeffMap d F K a x) := he 1 x
  exact ⟨e, left, right_square_of_left d F a b f left⟩

end FanoThreefolds.PanelE.PointProjAtlas
