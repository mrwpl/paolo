import Negativity.DegreeHeightOneDetection
import Negativity.DegreeNormalPrincipalAssociated

/-!
The principal-ideal form of Krull's height-one intersection theorem, proved
for Noetherian normal domains without separability or field assumptions.
This is the algebraic core of the Cartier-to-Weil injectivity bridge.
-/

namespace Negativity

/-- In a Noetherian normal domain, membership in a nonzero principal ideal
can be tested after localizing at every height-one prime. -/
theorem normalDomain_mem_principal_of_height_one_localizations
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R]
    (a b : R) (hb : b ≠ 0)
    (hloc : ∀ P : Ideal R, [P.IsPrime] → P.height = 1 →
      algebraMap R (Localization.AtPrime P) a ∈
        (Ideal.span {b}).map (algebraMap R (Localization.AtPrime P))) :
    a ∈ Ideal.span {b} :=
  ideal_mem_of_mem_height_one_localizations (Ideal.span {b}) a
    (fun P hP => normalDomain_associated_principal_height_one b hb P hP)
    hloc

/-- A ratio that is a unit in every height-one localization is already a
unit ratio in a Noetherian normal domain. The two local divisibility
conditions express exactly the unit property, without a valuation oracle. -/
theorem normalDomain_unit_ratio_of_height_one_localizations
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R]
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ P : Ideal R, [P.IsPrime] → P.height = 1 →
      algebraMap R (Localization.AtPrime P) a ∈
        (Ideal.span {b}).map (algebraMap R (Localization.AtPrime P)))
    (hba : ∀ P : Ideal R, [P.IsPrime] → P.height = 1 →
      algebraMap R (Localization.AtPrime P) b ∈
        (Ideal.span {a}).map (algebraMap R (Localization.AtPrime P))) :
    ∃ u : Rˣ, a = (u : R) * b := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (normalDomain_mem_principal_of_height_one_localizations a b hb hab)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
    (normalDomain_mem_principal_of_height_one_localizations b a ha hba)
  have hdc : d * c = 1 := by
    apply mul_right_cancel₀ hb
    calc
      (d * c) * b = d * (c * b) := by ring
      _ = d * a := by rw [hc]
      _ = b := hd
      _ = 1 * b := by simp
  have hcd : c * d = 1 := by simpa only [mul_comm] using hdc
  refine ⟨Units.mkOfMulEqOne c d hcd, ?_⟩
  simpa only [Units.val_mkOfMulEqOne] using hc.symm

end Negativity
