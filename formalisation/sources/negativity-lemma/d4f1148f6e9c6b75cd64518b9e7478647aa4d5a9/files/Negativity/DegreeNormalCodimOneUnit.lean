import Negativity.DegreeLocalUnitSpread
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field

/-! Codimension-one normal scheme stalks are DVRs. At such a point,
zero actual scheme order means the rational function is a stalk unit. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem normalScheme_codimOne_stalk_isDVR
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (z : Y) (hz : coheight z = 1) :
    IsDiscreteValuationRing (Y.presheaf.stalk z) := by
  let S := Y.presheaf.stalk z
  letI : IsIntegrallyClosed S := hnormal z
  haveI : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le hz.le
  have hnotfield : ¬ IsField S := by
    intro hf
    have hdim := ringKrullDim_eq_zero_of_isField hf
    rw [ringKrullDim_stalk_eq_coheight, hz] at hdim
    exact one_ne_zero hdim
  have hnonzero (Q : Ideal S) (hQ : Q ≠ ⊥) (hQprime : Q.IsPrime) :
      Q = IsLocalRing.maximalIdeal S := by
    haveI : Q.IsPrime := hQprime
    have hmax : Q.IsMaximal :=
      (Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance) Q hQ hQprime
    exact IsLocalRing.eq_maximalIdeal hmax
  have hfour : IsIntegrallyClosed S ∧
      ∃! Q : Ideal S, Q ≠ ⊥ ∧ Q.IsPrime := by
    refine ⟨inferInstance, IsLocalRing.maximalIdeal S,
      ⟨?_, inferInstance⟩, ?_⟩
    · exact IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnotfield
    · intro Q hQ
      exact hnonzero Q hQ.1 hQ.2
  exact ((IsDiscreteValuationRing.TFAE S hnotfield).out 4 1).mp hfour

/-- The codimension-one zero-order criterion is valid on any normal
locally Noetherian integral scheme, in all dimensions. -/
theorem normalScheme_ord_zero_exists_stalkUnit
    (Y : Scheme.{u}) [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnormal : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (h : Y.functionField) (hh : h ≠ 0)
    (z : Y) (hz : coheight z = 1)
    (hord : Y.ord h z = 0) :
    ∃ v : (Y.presheaf.stalk z)ˣ,
      algebraMap (Y.presheaf.stalk z) Y.functionField v = h := by
  letI : IsDiscreteValuationRing (Y.presheaf.stalk z) :=
    normalScheme_codimOne_stalk_isDVR Y hnormal z hz
  have hval : Ring.ordFrac (Y.presheaf.stalk z) h = 1 := by
    have hv := (Y.ord_eq_iff hz hh).mp hord
    change Ring.ordFrac (Y.presheaf.stalk z) h =
      Multiplicative.ofAdd (0 : ℤ) at hv
    simpa using hv
  have hmem : h ∈ MonoidHom.mker (Ring.ordFrac (Y.presheaf.stalk z)) := hval
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hmem
  obtain ⟨a, ha, hmap⟩ := Submonoid.mem_map.mp hmem
  exact ⟨ha.unit, by simpa [ha.unit_spec] using hmap⟩

end Negativity
