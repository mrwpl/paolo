import FanoThreefolds.NativeGenusBoundCurveJets
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! A degree-one pencil tests completeness of a space of sections.
The same argument gives the product estimate for the linear forms
vanishing at a marked point on a line or conic. -/

open Module

universe u v w z t
namespace FanoThreefolds.PanelE.GenusBound.Ratio

noncomputable section
variable {k : Type u} [Field k] [IsAlgClosed k]
    {E : Type v} [AddCommGroup E] [Module k E]
    {F : Type w} [AddCommGroup F] [Module k F]

/-- Suppose sections in S span the fibre at the zero of x and,
for every member y − c x, a section divisible by that member
can have its factor replaced by x while staying in S. The quotient
by S then cannot have an eigenvector for the ratio y/x. -/
theorem pencil_span [FiniteDimensional k E] (S : Submodule k E)
    (x y : F →ₗ[k] E) (cover : ∀ s : E, ∃ z, s - x z ∈ S)
    (shift : ∀ (c : k) z, y z - c • x z ∈ S → x z ∈ S) : S = ⊤ := by
  by_contra small
  letI : Nontrivial (E ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr small
  let f := S.mkQ.comp x
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨s,rfl⟩ := S.mkQ_surjective a
    obtain ⟨z,hz⟩ := cover s
    exact ⟨z,((Submodule.Quotient.eq S).mpr hz).symm⟩
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let T := (S.mkQ.comp y).comp g
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨a,ha⟩ := hc.exists_hasEigenvector
  have right : S.mkQ (x (g a)) = a := LinearMap.ext_iff.mp hg a
  have rel : y (g a) - c • x (g a) ∈ S := by
    apply (Submodule.Quotient.eq S).mp
    change S.mkQ (y (g a)) = S.mkQ (c • x (g a))
    rw [map_smul,right]
    exact ha.apply_eq_smul
  exact ha.2 (right.symm.trans ((Submodule.Quotient.mk_eq_zero S).mpr (shift c (g a) rel)))

section Rank
variable {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

private theorem one_more (U : Submodule k V) (μ : V →ₗ[k] V →ₗ[k] W)
    (zero : ∀ x y, μ x y = 0 ↔ x ∈ U ∨ y ∈ U) (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2)
    (dim : finrank k V = finrank k U + e) :
    2 * e ≤ finrank k W + 1 := by
  classical
  have ne : U ≠ ⊤ := by
    intro eq
    rw [eq,finrank_top] at dim
    omega
  obtain ⟨x,_,no⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ne)
  have ker : LinearMap.ker (μ x) = U := by
    ext z
    rw [LinearMap.mem_ker,zero,or_iff_right no]
  have rank := (μ x).finrank_range_add_finrank_ker
  rw [ker] at rank
  have lower := (LinearMap.range (μ x)).finrank_le
  by_contra bad
  have two : e = 2 := by omega
  have onto := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (S := LinearMap.range (μ x)) (by omega))
  let Z := U ⊔ Submodule.span k {x}
  have xn : x ≠ 0 := fun h => no (h.symm ▸ U.zero_mem)
  have size := U.finrank_add_le_finrank_add_finrank (Submodule.span k {x})
  rw [finrank_span_singleton xn] at size
  have proper : Z ≠ ⊤ := by
    change finrank k Z ≤ _ at size
    intro eq
    rw [eq,finrank_top] at size
    omega
  obtain ⟨y,_,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  have all := pencil_span (⊥ : Submodule k W) (μ x) (μ y) (by
    intro a
    obtain ⟨z,rfl⟩ := onto a
    exact ⟨z,by rw [sub_self]; exact Submodule.zero_mem _⟩) (by
    intro c z h
    have relation : μ (y - c • x) z = 0 := by
      rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply]
      exact (Submodule.mem_bot k).mp h
    have notin : y - c • x ∉ U := by
      intro mem
      apply hy
      have h' : y - c • x + c • x ∈ Z :=
        Submodule.add_mem _ (Submodule.mem_sup_left mem)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))))
      rwa [sub_add_cancel] at h'
    exact (Submodule.mem_bot k).mpr ((zero x z).mpr (Or.inr (((zero _ _).mp relation).resolve_left notin))))
  have low : finrank k (⊥ : Submodule k W) = finrank k (⊤ : Submodule k W) :=
    congrArg (fun Q : Submodule k W => finrank k Q) all
  rw [finrank_bot,finrank_top] at low
  omega

/-- Bound the mixed products using the point jet rank and the
integral restriction of products to the curve. -/
theorem mixed_rank (μ : V →ₗ[k] V →ₗ[k] W) (U P : Submodule k V) (K : Submodule k W)
    (le : U ≤ P) (prime : ∀ x y, μ x y ∈ K ↔ x ∈ U ∨ y ∈ U)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2) (dim : finrank k P = finrank k U + e)
    (jet : finrank k (pairSpace μ P) + 4 = finrank k W) :
    finrank k (mixedSpace μ U P) + 2 * e + 3 ≤ finrank k W := by
  let B := pairSpace μ P
  let J := K.comap B.subtype
  let L := U.comap P.subtype
  let ν : P →ₗ[k] P →ₗ[k] (B ⧸ J) := (J.mkQ.compRight k).comp (subproducts μ P)
  have prod (x y : P) : ν x y = 0 ↔ x ∈ L ∨ y ∈ L := by
    change J.mkQ (subproducts μ P x y) = 0 ↔ _
    rw [← LinearMap.mem_ker,J.ker_mkQ]
    exact prime x y
  have bound := one_more L ν prod e pos small
    (dim.trans (congrArg (fun a => a + e) (Submodule.comapSubtypeEquivOfLe le).finrank_eq.symm))
  have mem : mixedSpace μ U P ≤ B := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact pair_mem μ P ⟨x,le x.property⟩ y
  have sub : (mixedSpace μ U P).comap B.subtype ≤ J := by
    have zero : mixedSpace μ U P ≤ K := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x,y⟩,rfl⟩
      exact (prime x y).mpr (Or.inl x.property)
    exact Submodule.comap_mono zero
  have mono := (Submodule.comapSubtypeEquivOfLe mem).finrank_eq.ge.trans (Submodule.finrank_mono sub)
  have rk := J.finrank_quotient_add_finrank
  change finrank k B + 4 = _ at jet
  omega

/-- The mixed products have codimension at least two inside the
space of products vanishing on the curve. -/
theorem mixed_codimension (μ : V →ₗ[k] V →ₗ[k] W) (U P : Submodule k V) (K : Submodule k W)
    (le : U ≤ P) (prime : ∀ x y, μ x y ∈ K ↔ x ∈ U ∨ y ∈ U)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2) (dim : finrank k P = finrank k U + e)
    (cut : finrank k W ≤ finrank k K + 2 * e + 1)
    (jet : finrank k (pairSpace μ P) + 4 = finrank k W) :
    finrank k (mixedSpace μ U P) + 2 ≤ finrank k K := by
  have := mixed_rank μ U P K le prime e pos small dim jet
  omega

/-- In particular a normal derivative with values in a space of
dimension at most two is onto as soon as its kernel is mixed. -/
theorem fibre_of_mixed (μ : V →ₗ[k] V →ₗ[k] W) (U P : Submodule k V) (K : Submodule k W)
    {G : Type z} [AddCommGroup G] [Module k G] [FiniteDimensional k G]
    (rank : finrank k G ≤ 2) (d : K →ₗ[k] G)
    (bound : finrank k (mixedSpace μ U P) + 2 ≤ finrank k K)
    (kill : ∀ w : K, d w = 0 → w.val ∈ mixedSpace μ U P) :
    Function.Surjective d := by
  have sub : (LinearMap.ker d).map K.subtype ≤ mixedSpace μ U P := by
    rintro _ ⟨w,hw,rfl⟩
    exact kill w (LinearMap.mem_ker.mp hw)
  have mono := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at mono
  have eq := d.finrank_range_add_finrank_ker
  have high := (LinearMap.range d).finrank_le
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  omega

end Rank
end
end FanoThreefolds.PanelE.GenusBound.Ratio
