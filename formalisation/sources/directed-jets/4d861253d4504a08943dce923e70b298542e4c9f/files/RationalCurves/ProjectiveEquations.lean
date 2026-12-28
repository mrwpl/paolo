import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.ProjectiveVanishingIdeal

/-! Version 13, lines 149–153. Positive-degree equations for the
scheme-theoretic image, with a uniform bound. The coordinate-cover and
degree-zero arguments adapt the local arguments of
MiyaokaMori.Paper.S2WeightedJets.Cone.MmsetupExists (Apache-2.0)
to any nonempty source and closed immersion. We extract a finite subset
directly from the union of the actual vanishing pieces. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
universe u
namespace RationalCurves.Projective
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ} {Y : Scheme.{u}}
  (j : Y ⟶ ProjectiveSpace N K)

abbrev grading (K : Type u) [Field K] (N : ℕ) :=
  homogeneousSubmodule (Fin (N+1)) K

def standard (K : Type u) [Field K] {N : ℕ} (i : Fin (N+1)) :
    (ProjectiveSpace N K).affineOpens :=
  ⟨Proj.basicOpen (grading K N) (X i),
    Proj.isAffineOpen_basicOpen _ _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X K i))
      Nat.one_pos⟩

theorem coordinate_cover (y : ProjectiveSpace N K) :
    ∃ i : Fin (N+1), y ∈ (standard K i).val := by
  have h : (⨆ i : Fin (N+1), Proj.basicOpen (grading K N) (X i)) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top' (grading K N) X
      (fun i => ⟨1,isHomogeneous_X K i⟩)
    apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact (Algebra.adjoin (grading K N 0)
        (Set.range (X : Fin (N+1) → MvPolynomial (Fin (N+1)) K))).algebraMap_mem
        ⟨C a,isHomogeneous_C _ a⟩
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i,rfl⟩)
  exact Opens.mem_iSup.mp (h.ge (Set.mem_univ y))

theorem zero_piece [IsClosedImmersion j] [Nonempty Y] {p : MvPolynomial (Fin (N+1)) K}
    (hp : p ∈ projectiveVanishingIdealDeg j.ker 0) : p = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨i, hi⟩ := coordinate_cover (j.base x)
  let D := standard K i
  have : Nonempty (j ⁻¹ᵁ D.val) :=
    ⟨⟨x, (Scheme.Hom.mem_preimage j).mpr hi⟩⟩
  obtain ⟨h0,hs⟩ := hp
  let a : grading K N 0 := ⟨p,h0⟩
  have hconst : p = C (p.coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr h0)
  by_contra hne
  have ha : IsUnit a := by
    have h : a = algebraMap K (grading K N 0) (p.coeff 0) := by
      apply Subtype.ext
      exact hconst
    rw [h]
    exact (isUnit_iff_ne_zero.mpr (show p.coeff 0 ≠ 0 from fun e =>
      hne (by rw [hconst, e, map_zero]))).map _
  let u := HomogeneousLocalization.fromZeroRingHom (grading K N)
    (Submonoid.powers (X i)) a
  have hu : IsUnit u := ha.map _
  let s := (Proj.awayToSection (grading K N) (X i)).hom u
  have hmm : s ∈ j.ker.ideal D := by
    have h := hs i
    have e : HomogeneousLocalization.Away.mk (grading K N)
        ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X K i)) 0 p h0 = u := by
      apply HomogeneousLocalization.val_injective
      rfl
    unfold s
    rw [← e]
    exact h
  rw [Scheme.Hom.ker_apply] at hmm
  exact ((hu.map (Proj.awayToSection (grading K N) (X i)).hom).map (j.app D).hom).ne_zero
    (RingHom.mem_ker.mp hmm)

structure Equations where
  indices : Type u
  [finite : Fintype indices]
  poly : indices → MvPolynomial (Fin (N+1)) K
  deg : indices → ℕ
  pos : ∀ i, 0 < deg i
  vanishes : ∀ i, poly i ∈ projectiveVanishingIdealDeg j.ker (deg i)
  generates : Ideal.span (Set.range poly) = (projectiveVanishingIdeal j.ker).toIdeal

attribute [instance] Equations.finite

theorem finite_equations [IsClosedImmersion j] [Nonempty Y] : Nonempty (Equations j) := by
  classical
  let S := {p | ∃ d : ℕ, 0 < d ∧ p ∈ projectiveVanishingIdealDeg j.ker d}
  have hS : Ideal.span S = (projectiveVanishingIdeal j.ker).toIdeal := by
    change Ideal.span S = Ideal.span (⋃ d, projectiveVanishingIdealDeg j.ker d)
    apply le_antisymm
    · exact Ideal.span_mono (fun p ⟨d,_,hp⟩ => Set.mem_iUnion.mpr ⟨d,hp⟩)
    apply Ideal.span_le.mpr
    intro p hp
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hp
    rcases d.eq_zero_or_pos with e|e
    · subst d
      rw [zero_piece j hd]
      exact zero_mem _
    exact Ideal.subset_span ⟨d,e,hd⟩
  have hfg : (Submodule.span (MvPolynomial (Fin (N+1)) K) S).FG :=
    Ideal.fg_of_isNoetherianRing _
  obtain ⟨T, hsub, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  have ht : ∀ i : T, ∃ d : ℕ, 0 < d ∧ i.val ∈ projectiveVanishingIdealDeg j.ker d :=
    fun i => hsub i.property
  choose d hpos hv using ht
  refine ⟨⟨T, fun i => i.val, d, hpos, hv, ?_⟩⟩
  have hr : Set.range (fun i : T => i.val) = (T : Set _) := Subtype.range_coe
  rw [hr, ← hS]
  exact hspan.symm

theorem Equations.homogeneous (E : Equations j) (i : E.indices) :
    (E.poly i).IsHomogeneous (E.deg i) := (E.vanishes i).1

def Equations.bound (E : Equations j) : ℕ := Finset.univ.sup E.deg + 1

theorem Equations.le_bound (E : Equations j) (i : E.indices) :
    E.deg i ≤ E.bound j := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ i))

end
end RationalCurves.Projective
