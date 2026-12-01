import Negativity.ProjectiveFiniteFlat
import Mathlib.RingTheory.Algebraic.Integral

/-! Algebraic rational elements are regular in integrally closed stalks,
provided the base-field algebra maps commute. This is the local algebra
step in proving that a nonglobal rational function gives a dominant
projective-line map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Negativity

/-- An element of a fraction field algebraic over a subfield is contained
in any integrally closed intermediate domain. -/
theorem algebraic_element_mem_integrallyClosed_domain
    (k R K : Type*) [Field k] [CommRing R] [IsDomain R] [Field K]
    [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    [IsFractionRing R K] [IsIntegrallyClosed R]
    (x : K) (hx : IsAlgebraic k x) :
    ∃ r : R, algebraMap R K r = x := by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  exact hx.isIntegral.tower_top

/-- The chosen structure map from the base field to global functions also
acts on the function field by taking the germ at the generic point. -/
@[instance_reducible]
def functionFieldBaseAlgebra {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] (φ : k →+* Γ(C, ⊤)) :
    Algebra k C.functionField := by
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  exact RingHom.toAlgebra ((C.germToFunctionField ⊤).hom.comp φ)

/-- At each stalk, the same base-field map is obtained by taking the germ
of the corresponding global function. -/
@[instance_reducible]
def stalkBaseAlgebra {k : Type u} [Field k]
    (C : Scheme.{u}) [IsIntegral C] (φ : k →+* Γ(C, ⊤)) (x : C) :
    Algebra k (C.presheaf.stalk x) :=
  RingHom.toAlgebra ((C.presheaf.germ ⊤ x trivial).hom.comp φ)

/-- The base-field map on global sections determined by an actual scheme
morphism to `Spec k`. -/
def baseFieldToGlobalSections {k : Type u} [Field k]
    {C : Scheme.{u}} (sC : C ⟶ Spec (.of k)) : k →+* Γ(C, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ sC.appTop).hom

/-- An algebraic rational function on an integral scheme is regular at
every integrally closed stalk. The hypothesis uses the actual algebra
structure induced by the given base-field morphism. -/
theorem algebraic_functionField_mem_stalkRegular
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    (φ : k →+* Γ(C, ⊤))
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField)
    (halg : letI : Algebra k C.functionField := functionFieldBaseAlgebra C φ
      IsAlgebraic k h) (x : C) :
    h ∈ stalkRegularSubring C x := by
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  letI : Algebra k C.functionField := functionFieldBaseAlgebra C φ
  letI : Algebra k (C.presheaf.stalk x) := stalkBaseAlgebra C φ x
  haveI : IsScalarTower k (C.presheaf.stalk x) C.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    apply RingHom.ext
    intro a
    change (C.germToFunctionField ⊤).hom (φ a) =
      algebraMap (C.presheaf.stalk x) C.functionField
        ((C.presheaf.germ ⊤ x trivial).hom (φ a))
    exact (C.algebraMap_germ_eq_germToFunctionField
      (show x ∈ (⊤ : C.Opens) from trivial) (φ a)).symm
  letI : IsIntegrallyClosed (C.presheaf.stalk x) := hnormal x
  exact algebraic_element_mem_integrallyClosed_domain k
    (C.presheaf.stalk x) C.functionField h halg

/-- For a normal integral scheme over a field, every rational function
algebraic over the chosen base-field image comes from a global regular
function. This applies even when the base field is not algebraically closed. -/
theorem algebraic_functionField_is_global
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    (φ : k →+* Γ(C, ⊤))
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField)
    (halg : letI : Algebra k C.functionField := functionFieldBaseAlgebra C φ
      IsAlgebraic k h) :
    letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
    ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h := by
  letI : Nonempty (⊤ : C.Opens) := ⟨⟨genericPoint C, trivial⟩⟩
  apply exists_section_of_stalkRegular C ⊤ h
  intro x _
  exact algebraic_functionField_mem_stalkRegular C φ hnormal h halg x

/-- The exact converse needed for dominance: a rational function that is
not globally regular is transcendental over the base field. -/
theorem nonglobal_functionField_transcendental
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    (φ : k →+* Γ(C, ⊤))
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField)
    (hnot : ¬ (letI : Nonempty (⊤ : C.Opens) :=
      ⟨⟨genericPoint C, trivial⟩⟩
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h)) :
    letI : Algebra k C.functionField := functionFieldBaseAlgebra C φ
    Transcendental k h := by
  letI : Algebra k C.functionField := functionFieldBaseAlgebra C φ
  change ¬ IsAlgebraic k h
  intro halg
  exact hnot (algebraic_functionField_is_global C φ hnormal h halg)

/-- The same transcendence criterion stated directly from the curve's
structure morphism over `k`. -/
theorem nonglobal_functionField_transcendental_over_base
    {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C]
    (sC : C ⟶ Spec (.of k))
    (hnormal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (h : C.functionField)
    (hnot : ¬ (letI : Nonempty (⊤ : C.Opens) :=
      ⟨⟨genericPoint C, trivial⟩⟩
      ∃ a : Γ(C, ⊤), C.germToFunctionField ⊤ a = h)) :
    letI : Algebra k C.functionField :=
      functionFieldBaseAlgebra C (baseFieldToGlobalSections sC)
    Transcendental k h :=
  nonglobal_functionField_transcendental C
    (baseFieldToGlobalSections sC) hnormal h hnot

end Negativity
