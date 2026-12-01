import Negativity.ConnectedFibersFormalH0Limit
import Negativity.ConnectedFibersFormalQuotientCompatibility
import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
The canonical comparison homomorphism from the adic completion of the base ring to
compatible global sections on thickened fibers.  Its bijectivity is the substantive
formal-functions theorem and is not assumed here.
-/

open CategoryTheory AlgebraicGeometry

namespace Negativity

universe u

variable (R : Type u) [CommRing R] (I : Ideal R)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

theorem adicEval_factor {m n : ℕ} (hmn : m ≤ n) (a : AdicCompletion I R) :
    infinitesimalQuotientMap R I hmn (AdicCompletion.evalₐ I (n + 1) a) =
      AdicCompletion.evalₐ I (m + 1) a := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R a
  simp only [AdicCompletion.evalₐ_mk, infinitesimalQuotientMap,
    Ideal.Quotient.factor_mk]
  apply Eq.symm
  have hid : (I ^ (m + 1) • ⊤ : Ideal R) = I ^ (m + 1) := by
    ext x
    simp
  have hmem := (SModEq.sub_mem).mp (s.property (Nat.add_le_add_right hmn 1))
  change (s.val (m + 1) - s.val (n + 1)) ∈
    (I ^ (m + 1) • ⊤ : Ideal R) at hmem
  rw [hid] at hmem
  exact (Ideal.Quotient.eq).2 hmem

/-- Evaluation at level `n`, followed by pullback to the thickened fiber. -/
noncomputable def completionSections (n : ℕ) :
    AdicCompletion I R →+* infinitesimalGlobalSections R I f n :=
  (infinitesimalQuotientSections R I f n).hom.comp
    (AdicCompletion.evalₐ I (n + 1)).toRingHom

/-- The canonical map from completion to the actual H⁰ inverse-limit ring. -/
noncomputable def completionToH0Limit :
    AdicCompletion I R →+* infinitesimalH0Limit R I f where
  toFun a := ⟨fun n ↦ completionSections R I f n a, by
    intro m n hmn
    have h := infinitesimalQuotientSections_compatible R I f hmn
    have h' := (congrArg (fun g : CommRingCat.of (R ⧸ I ^ (n + 1)) ⟶
      infinitesimalGlobalSections R I f m =>
      g (AdicCompletion.evalₐ I (n + 1) a)) h).symm
    simpa [completionSections, CommRingCat.comp_apply, adicEval_factor R I hmn a] using h'⟩
  map_one' := by
    apply Subtype.ext
    funext n
    exact map_one (completionSections R I f n)
  map_mul' a b := by
    apply Subtype.ext
    funext n
    exact map_mul (completionSections R I f n) a b
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero (completionSections R I f n)
  map_add' a b := by
    apply Subtype.ext
    funext n
    exact map_add (completionSections R I f n) a b

theorem completionToH0Limit_of (r : R) :
    completionToH0Limit R I f (AdicCompletion.of I R r) =
      baseSectionsLimit R I f r := by
  apply Subtype.ext
  funext n
  change infinitesimalQuotientSections R I f n
      (AdicCompletion.evalₐ I (n + 1) (AdicCompletion.of I R r)) =
    infinitesimalBaseSections R I f n r
  rw [AdicCompletion.evalₐ_of]
  have h := infinitesimalBaseSections_factors R I f n
  exact congrArg (fun g : CommRingCat.of R ⟶ infinitesimalGlobalSections R I f n => g r) h

end Negativity
