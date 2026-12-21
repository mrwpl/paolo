import FanoThreefolds.PanelEPointProjAtlasForms

noncomputable section

open TensorProduct
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas.CoefficientChange

universe u v w z

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- The ring equivalence retains each scheme's chosen coefficient algebra. -/
abbrev RingComparison {A : Type w} {B : Type z} [CommRing A] [CommRing B]
    (p : Algebra k A) (q : Algebra K B) := letI := p; letI := q; K ⊗[k] A ≃ₐ[K] B

def ringMap {A B : Type*} [CommRing A] [CommRing B] {p : Algebra k A} {q : Algebra K B}
    (e : RingComparison p q) : A →+* B := by
  letI := p
  letI := q
  exact e.toRingHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom

/-- Transporting the presentation from a polynomial coefficient algebra to the
equal structure-map coefficient algebra preserves its effect on all functions. -/
theorem recast {A B : Type*} [CommRing A] [CommRing B] {p p' : Algebra k A}
    {q q' : Algebra K B} (hp : p = p') (hq : q = q') (e : RingComparison p q) :
    ∃ e' : RingComparison p' q', ringMap e' = ringMap e := by
  cases hp
  cases hq
  exact ⟨e,rfl⟩

section Rings
variable {A B : Type*} [CommRing A] [CommRing B] [pa : Algebra k A] [qb : Algebra K B]
  (e : RingComparison pa qb)

private abbrev groundAlg (k K B : Type*) [Field k] [Field K] [Algebra k K] [CommRing B]
    [Algebra K B] : Algebra k B := ((algebraMap K B).comp (algebraMap k K)).toAlgebra

private theorem groundTower :
    letI := groundAlg k K B
    IsScalarTower k K B := by
  letI := groundAlg k K B
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

private theorem chartTower :
    letI := groundAlg k K B
    letI := (ringMap e).toAlgebra
    IsScalarTower k A B := by
  letI := groundAlg k K B
  letI := (ringMap e).toAlgebra
  letI : IsScalarTower k K B := groundTower (k := k) (K := K) (B := B)
  let f := (e.toAlgHom.restrictScalars k).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A)
  exact IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm

private theorem chartPushout :
    letI := groundAlg k K B
    letI := (ringMap e).toAlgebra
    letI := groundTower (k := k) (K := K) (B := B)
    letI := chartTower e
    Algebra.IsPushout k K A B := by
  letI := groundAlg k K B
  letI := (ringMap e).toAlgebra
  letI := groundTower (k := k) (K := K) (B := B)
  letI := chartTower e
  exact ⟨IsBaseChange.of_equiv e.toLinearEquiv (fun _ => rfl)⟩

abbrev DualThree (k A : Type*) [Field k] [CommRing A] [Algebra k A] :=
  Module.Dual A ↥(⋀[A]^3 Ω[A⁄k])

def onDual (l : DualThree k A) : DualThree K B := by
  letI := groundAlg k K B
  letI := (ringMap e).toAlgebra
  letI := groundTower (k := k) (K := K) (B := B)
  letI := chartTower e
  letI := chartPushout e
  exact extendFunctional (PointCover.affineThreeFormsBaseChange k K A B) l

def onDualEquiv [Algebra.FiniteType k A] :
    K ⊗[k] DualThree k A ≃ₗ[K] DualThree K B := by
  letI := groundAlg k K B
  letI := (ringMap e).toAlgebra
  letI := groundTower (k := k) (K := K) (B := B)
  letI := chartTower e
  letI := chartPushout e
  exact (exists_functionals_field_extension k K A B).choose

theorem onDualEquiv_one [Algebra.FiniteType k A] (l : DualThree k A) :
    onDualEquiv e (1 ⊗ₜ[k] l) = onDual e l := by
  letI := groundAlg k K B
  letI := (ringMap e).toAlgebra
  letI := groundTower (k := k) (K := K) (B := B)
  letI := chartTower e
  letI := chartPushout e
  exact (exists_functionals_field_extension k K A B).choose_spec l

theorem onDual_wedge (l : DualThree k A) (a : Fin 3 → A) :
    onDual e l (exteriorPower.ιMulti B 3 fun i => KaehlerDifferential.D K B (ringMap e (a i))) =
    ringMap e (l (exteriorPower.ιMulti A 3 fun i => KaehlerDifferential.D k A (a i))) := by
  letI := groundAlg k K B
  letI := (ringMap e).toAlgebra
  letI := groundTower (k := k) (K := K) (B := B)
  letI := chartTower e
  letI := chartPushout e
  change extendFunctional (PointCover.affineThreeFormsBaseChange k K A B) l
    (exteriorPower.ιMulti B 3 fun i => KaehlerDifferential.D K B (algebraMap A B (a i))) = _
  rw [← PointCover.affineThreeFormsBaseChange_one_d k K A B a, extendFunctional_one] <;> rfl

end Rings

/-- The field action on duals commutes with localization in an actual commuting
square, with the coefficient-algebra structures supplied by its ring equivalences. -/
theorem restriction {A B A' B' : Type*} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [pa : Algebra k A] [pb : Algebra k B] [qa : Algebra K A'] [qb : Algebra K B']
    [Algebra A B] [Algebra A' B'] [IsScalarTower k A B] [IsScalarTower K A' B']
    [Algebra.FormallyEtale A B] [Algebra.FormallyEtale A' B']
    (e : RingComparison pa qa) (v : RingComparison pb qb)
    (comm : ∀ a, ringMap v (algebraMap A B a) = algebraMap A' B' (ringMap e a)) (l : DualThree k A) :
    onDual v (extendFunctional (etaleThreeForms k A B) l) =
    extendFunctional (etaleThreeForms K A' B') (onDual e l) := by
  letI := groundAlg k K A'
  letI := groundAlg k K B'
  letI := (ringMap e).toAlgebra
  letI := (ringMap v).toAlgebra
  letI := groundTower (k := k) (K := K) (B := A')
  letI := groundTower (k := k) (K := K) (B := B')
  letI := chartTower e
  letI := chartTower v
  letI := chartPushout e
  letI := chartPushout v
  letI : Algebra A B' := ((algebraMap A' B').comp (ringMap e)).toAlgebra
  letI : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq fun a => (comm a).symm
  exact (functional_restriction_square k K A B A' B' l).symm

end FanoThreefolds.PanelE.PointProjAtlas.CoefficientChange
