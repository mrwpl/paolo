import Negativity.DegreeSemanticNormalizedWeightFinite
import Mathlib.RingTheory.LocalRing.Length

/-! A finite weighted local parameter contribution with nonzero local
quotient forces the residue extension to be finite-dimensional. -/

noncomputable section

namespace Negativity

universe u v

theorem residueField_finite_of_parameter_weight_ne_top
    (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    (t : R) (htS : (algebraMap R S) t ∈ IsLocalRing.maximalIdeal S)
    (hweight : Module.length S (S ⧸ Ideal.span {(algebraMap R S) t}) *
      Module.length (IsLocalRing.ResidueField R)
        (IsLocalRing.ResidueField S) ≠ ⊤) :
    Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) := by
  have hnotunit : ¬ IsUnit ((algebraMap R S) t) := by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using htS
  have hproper : Ideal.span {(algebraMap R S) t} ≠ (⊤ : Ideal S) := by
    intro htop
    exact hnotunit (Ideal.span_singleton_eq_top.mp htop)
  haveI : Nontrivial (S ⧸ Ideal.span {(algebraMap R S) t}) :=
    Submodule.Quotient.nontrivial_iff.mpr hproper
  have hpos : 0 < Module.length S (S ⧸ Ideal.span {(algebraMap R S) t}) :=
    Module.length_pos
  have hres : Module.length (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField S) ≠ ⊤ := by
    intro htop
    apply hweight
    rw [htop]
    exact ENat.mul_top hpos.ne'
  have hfl := Module.length_ne_top_iff.mp hres
  haveI : IsNoetherian (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField S) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  infer_instance

end Negativity
