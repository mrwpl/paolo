import FanoThreefolds.NativeGenusBoundPolarLine

/-! An integral degree-two curve with no common tangent direction for
the containing quadrics spans an actual plane. The two affine variables
and two pivot rows of its plane are chosen over the original field. -/

open MvPolynomial Module
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Projection

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsDomain R]
    {n : ℕ} {J : Type}

/-- A nonconstant parametrization along just one affine direction forces
both the quadratic and the linear coefficients to vanish. -/
private theorem single_direction (x b : Fin (n+1) → k) (t : R)
    (ρ : R →ₐ[k] k) (ht : t ≠ 0) (mark : ρ t = 0)
    (F : polyGrading k n 2) (atx : aeval x F.val = 0)
    (along : aeval (fun i => algebraMap k R (x i) + t * algebraMap k R (b i)) F.val = 0) :
    aeval b F.val = 0 ∧ directional x b F.val = 0 := by
  have v := quadric_on_line x b (1 : R) t F.val F.property
  simp only [one_mul,atx,map_zero,mul_zero,zero_add,along] at v
  have rel : algebraMap k R (directional x b F.val) + t * algebraMap k R (aeval b F.val) = 0 := by
    have factored : t * (algebraMap k R (directional x b F.val) +
        t * algebraMap k R (aeval b F.val)) = 0 := by
      rw [mul_add,← mul_assoc t t,← pow_two]
      exact v.symm
    exact (mul_eq_zero.mp factored).resolve_left ht
  have linear : directional x b F.val = 0 := by
    have h := congrArg ρ rel
    simpa only [map_add,map_mul,ρ.commutes,Algebra.algebraMap_self_apply,mark,zero_mul,
      add_zero,map_zero] using h
  rw [linear,map_zero,zero_add] at rel
  exact ⟨(map_eq_zero_iff _ (algebraMap k R).injective).mp
    ((mul_eq_zero.mp rel).resolve_left ht),linear⟩

private theorem pair_unique {u v : R} (ind : LinearIndependent k ![u,v])
    (a b c d : k) (q : a • u + b • v = c • u + d • v) : a = c ∧ b = d := by
  have z : ∑ i : Fin 2, ![a-c,b-d] i • ![u,v] i = 0 := by
    rw [Fin.sum_univ_two]
    change (a-c) • u + (b-d) • v = 0
    rw [sub_smul,sub_smul,sub_add_sub_comm,q,sub_self]
  have h := Fintype.linearIndependent_iff.mp ind ![a-c,b-d] z
  exact ⟨sub_eq_zero.mp (h 0),sub_eq_zero.mp (h 1)⟩

private theorem pair_span (δ : Fin (n+1) → R)
    (low : finrank k (Submodule.span k (Set.range δ)) ≤ 2) (r s : Fin (n+1))
    (ind : LinearIndependent k ![δ r,δ s]) :
    ∃ u v : Fin (n+1) → k, ∀ i, u i • δ r + v i • δ s = δ i := by
  letI : Module.Finite k (Submodule.span k (Set.range δ)) :=
    Module.Finite.span_of_finite k (Set.finite_range δ)
  have rank := finrank_span_eq_card ind
  rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at rank
  have sub : Submodule.span k ({δ r,δ s} : Set R) ≤ Submodule.span k (Set.range δ) := by
    apply Submodule.span_mono
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | h
    · exact ⟨r,rfl⟩
    · exact ⟨s,(Set.mem_singleton_iff.mp h).symm⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub (low.trans rank.ge)
  have each (i) : ∃ c d : k, c • δ r + d • δ s = δ i := by
    apply Submodule.mem_span_pair.mp
    rw [eq]
    exact Submodule.subset_span ⟨i,rfl⟩
  choose u v h using each
  exact ⟨u,v,h⟩

/-- Row pivots of an affine plane through x, normalized in the chart a. -/
structure Pivots (a r s : Fin (n+1)) (u v : Fin (n+1) → k) : Prop where
  atMark : u a = 0 ∧ v a = 0
  first : u r = 1 ∧ v r = 0
  second : u s = 0 ∧ v s = 1

theorem affine_plane (a : Fin (n+1)) (x : Fin (n+1) → k)
    (δ : Fin (n+1) → R) (zero : δ a = 0) (varies : ∃ i, δ i ≠ 0)
    (ρ : R →ₐ[k] k) (specializes : ∀ i, ρ (δ i) = 0)
    (low : finrank k (Submodule.span k (Set.range δ)) ≤ 2)
    (F : J → polyGrading k n 2)
    (atx : ∀ i, aeval x (F i).val = 0)
    (along : ∀ i, aeval (fun j => algebraMap k R (x j) + δ j) (F i).val = 0)
    (avoid : ∀ b : Fin (n+1) → k, b a = 0 → (∀ i, aeval b (F i).val = 0) →
      (∀ i, directional x b (F i).val = 0) → b = 0) :
    ∃ (r s : Fin (n+1)) (u v : Fin (n+1) → k),
      Pivots a r s u v ∧ LinearIndependent k ![δ r,δ s] ∧
      ∀ i, u i • δ r + v i • δ s = δ i := by
  classical
  obtain ⟨s,ns⟩ := varies
  have exists_second : ∃ r, ∀ c : k, c • δ s ≠ δ r := by
    by_contra! bad
    choose b hb using bad
    have pivot : b a = 0 := (smul_eq_zero.mp ((hb a).trans zero)).resolve_right ns
    have z (i) : aeval b (F i).val = 0 ∧ directional x b (F i).val = 0 := by
      apply single_direction x b (δ s) ρ ns (specializes s) (F i) (atx i)
      have e (j) : δ s * algebraMap k R (b j) = δ j := by
        rw [mul_comm,← Algebra.smul_def]
        exact hb j
      simpa only [e] using along i
    have b0 := avoid b pivot (fun i => (z i).1) (fun i => (z i).2)
    exact ns ((hb s).symm.trans (by rw [b0,Pi.zero_apply,zero_smul]))
  obtain ⟨r,hr⟩ := exists_second
  have ind : LinearIndependent k ![δ r,δ s] := linearIndependent_fin2.mpr ⟨ns,hr⟩
  obtain ⟨u,v,e⟩ := pair_span δ low r s ind
  refine ⟨r,s,u,v,⟨?_,?_,?_⟩,ind,e⟩
  · exact pair_unique ind (u a) (v a) 0 0 ((e a).trans (by rw [zero,zero_smul,zero_smul,zero_add]))
  · exact pair_unique ind (u r) (v r) 1 0 ((e r).trans (by rw [one_smul,zero_smul,add_zero]))
  · exact pair_unique ind (u s) (v s) 0 1 ((e s).trans (by rw [zero_smul,one_smul,zero_add]))

end FanoThreefolds.PanelE.GenusBound.Conic
