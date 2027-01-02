import RationalCurves.SpecializeFiniteType
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Specialize a surviving nonradial prime to a character over the original
algebraically closed field. The pinned/first-party Jacobson--Zariski lemma
support preserves the field map and avoids a radial element. Above a
maximal base prime, the resulting character has exactly that base kernel.
No bend-and-break or rational-curve endpoint is used. -/

universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
variable {K A B : Type u} [Field K] [IsAlgClosed K] [CommRing A] [CommRing B]

theorem nonradial_character_of_prime (ι : K →+* B) (hι : ι.FiniteType)
    (I J : Ideal B) (P : PrimeSpectrum B)
    (hP : P ∈ PrimeSpectrum.zeroLocus (I : Set B) \ PrimeSpectrum.zeroLocus (J : Set B)) :
    ∃ β : B →+* K, β.comp ι = RingHom.id K ∧ I ≤ RingHom.ker β ∧
      ¬J ≤ RingHom.ker β ∧ P.asIdeal ≤ RingHom.ker β := by
  obtain ⟨w,hwJ,hwP⟩ := Set.not_subset.mp hP.2
  obtain ⟨β,hβ,hPβ,hwβ⟩ := RationalCurves.Specialize.avoid ι hι P.asIdeal w hwP
  refine ⟨β,hβ,fun x hx => hPβ (hP.1 hx),?_,hPβ⟩
  intro hJ
  exact hwβ (hJ hwJ)

theorem nonradial_character_above_maximal (κ : K →+* A) (ρ : A →+* B)
    (hκ : κ.FiniteType) (hρ : ρ.FiniteType)
    (I J : Ideal B) (p : PrimeSpectrum A) (hp : p.asIdeal.IsMaximal)
    (P : PrimeSpectrum B)
    (hP : P ∈ PrimeSpectrum.zeroLocus (I : Set B) \ PrimeSpectrum.zeroLocus (J : Set B))
    (hbase : PrimeSpectrum.comap ρ P = p) :
    ∃ β : B →+* K, β.comp (ρ.comp κ) = RingHom.id K ∧ I ≤ RingHom.ker β ∧
      ¬J ≤ RingHom.ker β ∧ RingHom.ker (β.comp ρ) = p.asIdeal := by
  obtain ⟨β,hβ,hI,hJ,hPβ⟩ := nonradial_character_of_prime (ρ.comp κ) (hρ.comp hκ) I J P hP
  have hpk : p.asIdeal ≤ RingHom.ker (β.comp ρ) := by
    intro a ha
    have hpa : ρ a ∈ P.asIdeal := by
      change a ∈ (PrimeSpectrum.comap ρ P).asIdeal
      rwa [hbase]
    exact hPβ hpa
  exact ⟨β,hβ,hI,hJ,(hp.eq_of_le (RingHom.ker_ne_top _) hpk).symm⟩

end
end RationalCurves.JetAlgebra
