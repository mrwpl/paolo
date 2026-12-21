import FanoThreefolds.ClaudeDeformationInvariantsUnit19

/-!
# Unit 20: the layers of the infinitesimal tower are free, given a chart-wise basis

Plugging the free trivialization of Unit 19 into the tower of infinitesimal neighbourhoods
`Z₀ ⟶ Z₁ ⟶ ⋯` of an immersion `i : Z ⟶ X`. If finitely many global sections `g j` of the ambient
open subscheme satisfy, on every affine chart `V` (with `K = K(V)` the defining ideal),
* (A) `K ^ (n + 1) = (g j)_j + K ^ (n + 2)`, and
* (B) `∑ g j * r j ∈ K ^ (n + 2) ↔ ∀ j, r j ∈ K`
(i.e. the `g j` form a basis of `K^{n+1}/K^{n+2}` over `R/K`), then the defining ideal sheaf of
`Zₙ ⟶ Zₙ₊₁` is a finite biproduct of copies of `𝒪_{Z₀}` — exactly the hypothesis `e n` of
Unit 16. For a fibre of a flat family (A), (B) hold for lifts of a basis of `𝔪^{n+1}/𝔪^{n+2}`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
universe u
namespace FanoThreefolds.PanelF.Claude20261208

open Stacks.Thickenings (globalRestrict app_globalRestrict nthOrderSucc nthOrderBottom
  nthOrderι nthOrderInfinitesimalNeighbourhood ker_app_nthOrderSucc ker_app_nthOrderBottom
  ker_app_nthOrderι isBasis_nthOrderChart idealModuleSheaf)

noncomputable local instance hasFiniteBiproducts_schemeModules' {X : Scheme.{u}} :
    HasFiniteBiproducts (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (K : Ideal R) (n : ℕ)
  {ι : Type} (g : ι → R)

/-- Condition (A) transported along the chart map. -/
theorem map_pow_succ_eq_span (hker : RingHom.ker φ = K ^ (n + 1 + 1))
    (hA : K ^ (n + 1) = Ideal.span (Set.range g) ⊔ K ^ (n + 1 + 1)) :
    Ideal.map φ (K ^ (n + 1)) = Ideal.span (Set.range fun j => φ (g j)) := by
  rw [hA, Ideal.map_sup, Ideal.map_span, ← hker, (Ideal.map_eq_bot_iff_le_ker _).2 le_rfl,
    sup_bot_eq]
  congr 1
  ext y
  simp

/-- Condition (B) transported along the chart map. -/
theorem sum_mul_eq_zero_iff_of_basis [Fintype ι] (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = K ^ (n + 1 + 1))
    (hK : ∀ r : ι → R, ∑ j, g j * r j ∈ K ^ (n + 1 + 1) ↔ ∀ j, r j ∈ K) (x : ι → S) :
    ∑ j, φ (g j) * x j = 0 ↔ ∀ j, x j ∈ Ideal.map φ K := by
  choose r hr using fun j => hφ (x j)
  have hx : x = fun j => φ (r j) := funext fun j => (hr j).symm
  subst hx
  have hmem : ∀ j, φ (r j) ∈ Ideal.map φ K ↔ r j ∈ K := fun j => by
    constructor
    · intro h
      obtain ⟨s, hs, hse⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).1 h
      have hd : r j - s ∈ RingHom.ker φ := by rw [RingHom.mem_ker, map_sub, hse, sub_self]
      rw [hker] at hd
      have hd' : r j - s ∈ K := Ideal.pow_le_self (by omega) hd
      have := K.add_mem hd' hs
      simpa using this
    · exact Ideal.mem_map_of_mem φ
  simp only [hmem]
  rw [← hK r, ← hker, RingHom.mem_ker, map_sum]
  simp only [map_mul]

end Algebra

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] (n : ℕ) {ι : Type} [Fintype ι]
  (g : ι → Γ(i.coborderRange.toScheme, ⊤))

/-- **Free layers of the infinitesimal tower.** Under the chart-wise basis conditions (A), (B),
the defining ideal sheaf of `Zₙ ⟶ Zₙ₊₁` is `⨁_ι 𝒪_{Z₀}` (pushed forward to `Zₙ₊₁`). -/
noncomputable def towerLayerFreeIso
    (hA : ∀ V : i.coborderRange.toScheme.affineOpens,
      i.liftCoborder.ker.ideal V ^ (n + 1) =
        Ideal.span (Set.range fun j => globalRestrict i.coborderRange.toScheme (g j) V.1) ⊔
          i.liftCoborder.ker.ideal V ^ (n + 1 + 1))
    (hB : ∀ (V : i.coborderRange.toScheme.affineOpens) (r : ι → Γ(i.coborderRange.toScheme, V.1)),
      ∑ j, globalRestrict i.coborderRange.toScheme (g j) V.1 * r j ∈
          i.liftCoborder.ker.ideal V ^ (n + 1 + 1) ↔ ∀ j, r j ∈ i.liftCoborder.ker.ideal V) :
    idealModuleSheaf (nthOrderSucc i n) ≅
      ⨁ fun _ : ι => (modulePushforward (nthOrderBottom i n).toLRSHom.toShHom).obj
        (SheafOfModules.unit
          (structureSheafRing (nthOrderInfinitesimalNeighbourhood i 0).toSheafedSpace)) :=
  freeTrivialization (nthOrderSucc i n) (nthOrderBottom i n)
    (fun j => (nthOrderι i (n + 1)).appTop.hom (g j)) (isBasis_nthOrderChart i (n + 1))
    (fun V => by
      rw [ker_app_nthOrderSucc]
      simp only [← app_globalRestrict]
      exact map_pow_succ_eq_span _ _ n _ (ker_app_nthOrderι i (n + 1) V) (hA V))
    (fun V x => by
      simp only [ker_app_nthOrderBottom, ← app_globalRestrict]
      exact sum_mul_eq_zero_iff_of_basis _ _ n _
        ((i.liftCoborder.ker ^ (n + 1 + 1)).subschemeι_app_surjective V)
        (ker_app_nthOrderι i (n + 1) V) (hB V) x)
    (fun V => Scheme.Hom.app_surjective (nthOrderBottom i n)
      (nthOrderι i (n + 1) ⁻¹ᵁ V.1) (V.2.preimage _))

end FanoThreefolds.PanelF.Claude20261208
