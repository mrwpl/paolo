import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Three local equations cannot isolate a closed point of dimension at least four. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace FanoThreefolds.PanelE.GenusBound.Movable

private theorem three_affine {M : Scheme.{u}} [IsLocallyNoetherian M] {U : M.Opens}
    (hU : IsAffineOpen U) (m : M) (hm : m ∈ U)
    (large : (4 : WithBot ℕ∞) ≤ ringKrullDim (M.presheaf.stalk m))
    (a : Fin 3 → Γ(M, U)) (van : ∀ i, m ∉ M.basicOpen (a i)) :
    ∃ y : M, y ∈ U ∧ y ≠ m ∧ ∀ i, y ∉ M.basicOpen (a i) := by
  classical
  let p := hU.primeIdealOf ⟨m,hm⟩
  have pm : hU.fromSpec p = m := hU.fromSpec_primeIdealOf _
  letI : Algebra Γ(M, U) (M.presheaf.stalk m) :=
    TopCat.Presheaf.algebra_section_stalk M.presheaf (⟨m,hm⟩ : U)
  letI : IsLocalization.AtPrime (M.presheaf.stalk m) p.asIdeal := hU.isLocalization_stalk ⟨m,hm⟩
  letI : IsNoetherianRing Γ(M, U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have ht := IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (M.presheaf.stalk m)
  have high : 4 ≤ p.asIdeal.height := by
    rw [ht] at large
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_ofNat]
    exact large
  have iff_mem (w : PrimeSpectrum Γ(M, U)) (i : Fin 3) :
      hU.fromSpec w ∉ M.basicOpen (a i) ↔ a i ∈ w.asIdeal := by
    change w ∉ (hU.fromSpec ⁻¹ᵁ M.basicOpen (a i)) ↔ _
    rw [hU.fromSpec_preimage_basicOpen]
    change (¬ a i ∉ w.asIdeal) ↔ a i ∈ w.asIdeal
    exact not_not
  let t := Finset.univ.image a
  have bound : t.card ≤ 3 :=
    Finset.card_image_le.trans (by simp)
  by_contra none
  have mini : p.asIdeal ∈ (Ideal.span (t : Set Γ(M, U))).minimalPrimes := by
    refine ⟨⟨p.isPrime,Ideal.span_le.mpr ?_⟩,?_⟩
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show z ∈ t from hz)
      exact (iff_mem p i).mp (by rw [pm]; exact van i)
    · intro I hI _
      let w : PrimeSpectrum Γ(M, U) := ⟨I,hI.1⟩
      have all (i : Fin 3) : hU.fromSpec w ∉ M.basicOpen (a i) :=
        (iff_mem w i).mpr (Ideal.span_le.mp hI.2
          (show a i ∈ t from Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
      have wu : hU.fromSpec w ∈ U := hU.range_fromSpec.subset ⟨w,rfl⟩
      have eq : hU.fromSpec w = m := by
        by_contra h
        exact none ⟨_,wu,h,all⟩
      have same : p = w := hU.fromSpec.isOpenEmbedding.injective (pm.trans eq.symm)
      exact (congrArg PrimeSpectrum.asIdeal same).le
  have lo : p.asIdeal.height ≤ 3 :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset mini).trans (by exact_mod_cast bound)
  exact (by decide : ¬(4 : ℕ∞) ≤ 3) (high.trans lo)

/-- The three scalar tests may be pulled back from different open subsets
of the target under different morphisms, for example three evaluations. -/
theorem three_tests {k : Type u} [Field k] [IsAlgClosed k] {M X : Scheme.{u}}
    (sM : M ⟶ Spec (.of k)) [LocallyOfFiniteType sM]
    (m : Spec (.of k) ⟶ M) (hm : m ≫ sM = 𝟙 _)
    (large : (4 : WithBot ℕ∞) ≤ ringKrullDim (M.presheaf.stalk (m default)))
    (O : M.Opens) (mo : m default ∈ O)
    (e : Fin 3 → (M ⟶ X)) (V : Fin 3 → X.Opens) (a : ∀ i, Γ(X, V i))
    (mem : ∀ i, e i (m default) ∈ V i)
    (van : ∀ i, e i (m default) ∉ X.basicOpen (a i)) :
    ∃ t : Spec (.of k) ⟶ M, t ≫ sM = 𝟙 _ ∧ t ≠ m ∧ t default ∈ O ∧
      ∀ i, e i (t default) ∈ V i ∧ e i (t default) ∉ X.basicOpen (a i) := by
  classical
  haveI : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian sM
  haveI : JacobsonSpace M := LocallyOfFiniteType.jacobsonSpace sM
  let x : M := m default
  have xc : IsClosed ({x} : Set M) := by
    have h := ((pointEquivClosedPoint sM) ⟨m,hm⟩).2
    have eq : x = ((pointEquivClosedPoint sM) ⟨m,hm⟩ : M) :=
      congrArg m.base (Subsingleton.elim _ _)
    rw [eq]
    exact h
  let W : Set M := (O : Set M) ∩ ⋂ i, ((e i ⁻¹ᵁ V i) : Set M)
  have wo : IsOpen W := O.isOpen.inter (isOpen_iInter_of_finite fun i => (e i ⁻¹ᵁ V i).isOpen)
  have xw : x ∈ W := ⟨mo,Set.mem_iInter.mpr mem⟩
  obtain ⟨_,⟨U,hU,rfl⟩,xu,uw⟩ := M.isBasis_affineOpens.exists_subset_of_mem_open xw wo
  have hu (i : Fin 3) : U ≤ e i ⁻¹ᵁ V i := fun _ hy => Set.mem_iInter.mp (uw hy).2 i
  let b (i : Fin 3) : Γ(M, U) := (e i).appLE (V i) U (hu i) (a i)
  have iff_van (y : M) (hy : y ∈ U) (i : Fin 3) :
      y ∉ M.basicOpen (b i) ↔ e i y ∉ X.basicOpen (a i) := by
    dsimp only [b]
    rw [Scheme.basicOpen_appLE]
    exact not_congr ⟨fun h => h.2, fun h => ⟨hy,h⟩⟩
  obtain ⟨y,yu,yne,yz⟩ := three_affine hU x xu large b (fun i => (iff_van x xu i).mpr (van i))
  let Z : Set M := ((U : Set M) ∩ {x}ᶜ) ∩ ⋂ i, (M.basicOpen (b i) : Set M)ᶜ
  have zl : IsLocallyClosed Z := (U.isOpen.inter xc.isOpen_compl).isLocallyClosed.inter
    (isClosed_iInter fun i => (M.basicOpen (b i)).isOpen.isClosed_compl).isLocallyClosed
  have zn : Z.Nonempty := ⟨y,⟨yu,yne⟩,Set.mem_iInter.mpr yz⟩
  obtain ⟨z,⟨⟨zu,zne⟩,zz⟩,zc⟩ := nonempty_inter_closedPoints zn zl
  let t := pointOfClosedPoint sM z zc
  have tz : t default = z := pointOfClosedPoint_apply _ _ _ _
  refine ⟨t,pointOfClosedPoint_comp sM z zc,?_,?_,?_⟩
  · intro eq
    exact zne (tz.symm.trans (congrArg (fun f : Spec (.of k) ⟶ M => f default) eq))
  · rw [tz]
    exact (uw zu).1
  · intro i
    rw [tz]
    exact ⟨hu i zu, (iff_van z zu i).mp (Set.mem_iInter.mp zz i)⟩

end FanoThreefolds.PanelE.GenusBound.Movable
