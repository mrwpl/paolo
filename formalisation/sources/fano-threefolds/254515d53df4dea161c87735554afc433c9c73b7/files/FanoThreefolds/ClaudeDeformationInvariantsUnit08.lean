import FanoThreefolds.ClaudeDeformationInvariantsUnit07
import FanoThreefolds.ClaudeDeformationInvariantsUnit04
import FanoThreefolds.PanelEGenus

/-!
# Unit 08: the anticanonical volume is constant along an actual family link

For an actual Fano threefold the higher cohomology of `-K` vanishes
(`PanelE.anticanonicalHigherVanishing`), so `χ(-K) = h⁰(-K)`, and
`(-K)³ = 2 h⁰(-K) - 6` (`PanelE.anticanonicalVolume_eq_twice_sections_sub_six`).
Unit 07 shows that `χ(X_q, -K_{X_q})` is the same at all rational points of a connected base,
so the actual anticanonical volume is the same for both ends of a `FamilyLink`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
universe u
namespace FanoThreefolds.PanelF.Claude20261208
open FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

theorem eulerSum_eq_finrank_zero_of_vanishing {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (G : X.Modules) (hv : ∀ q : ℕ, 0 < q → Subsingleton (cohomologyOverField k s G q)) :
    eulerSum k s G = (Module.finrank k (cohomologyOverField k s G 0) : ℤ) := by
  unfold eulerSum
  rw [finsum_eq_single _ 0]
  · simp
  · intro n hn
    have := hv n (Nat.pos_of_ne_zero hn)
    simp [Module.finrank_zero_of_subsingleton]

/-- For an actual Fano threefold, the actual anticanonical volume is `2 χ(-K) - 6`. -/
theorem hasAnticanonicalVolume_iff_eulerSum [IsAlgClosed k] [CharZero k]
    {X : SchemeOverField k} (hX : FanoMember X) (vol : ℤ) :
    HasAnticanonicalVolume X vol ↔
      vol = 2 * eulerSum k X.map (sheafDual (canonicalBundle X.map)) - 6 := by
  obtain ⟨v, sm, dim, ample⟩ := hX
  letI := v
  letI := sm
  letI invA : Stacks.Ample.IsInvertibleModule X.obj (sheafDual (canonicalBundle X.map)) :=
    PanelG.threefoldAnticanonicalInvertible X.map dim
  have hvol := PanelE.anticanonicalVolume_eq_twice_sections_sub_six X.map dim
    (sheafDual (canonicalBundle X.map)) (Iso.refl _) ample
  have hchi : eulerSum k X.map (sheafDual (canonicalBundle X.map)) =
      (Module.finrank k (globalSectionsOverField k X.map
        (sheafDual (canonicalBundle X.map))) : ℤ) := by
    rw [eulerSum_eq_finrank_zero_of_vanishing]
    · exact_mod_cast (finrank_globalSectionsOverField k X.map _).symm
    · exact fun q hq => PanelE.anticanonicalHigherVanishing X.map dim _ (Iso.refl _) ample q hq
  constructor
  · rintro ⟨v', sm', dim', h⟩
    rw [hchi, ← hvol]
    exact h.symm
  · intro h
    refine ⟨v, sm, dim, ?_⟩
    show selfIntersectionNumber k X.map (𝟙 X.obj) 3 dim.le
      (sheafDual (canonicalBundle X.map)) = vol
    rw [hvol, h, hchi]

/-- The actual anticanonical volume agrees at the two ends of a family link. -/
theorem hasAnticanonicalVolume_iff_of_familyLink [IsAlgClosed k] [CharZero k]
    {X Z : SchemeOverField k} (l : FamilyLink X Z) (vol : ℤ) :
    HasAnticanonicalVolume X vol ↔ HasAnticanonicalVolume Z vol := by
  obtain ⟨B, b, D, p, q, hconn, _, _, _, hp, hq, iX, iZ⟩ := l
  have := hconn
  have hχ := fanoFamily_anticanonical_eulerSum_eq D p hp p q
  rw [← hasAnticanonicalVolume_iff_of_overIso iX, ← hasAnticanonicalVolume_iff_of_overIso iZ,
    hasAnticanonicalVolume_iff_eulerSum (D.fano p hp),
    hasAnticanonicalVolume_iff_eulerSum (D.fano q hq), hχ]

end FanoThreefolds.PanelF.Claude20261208
