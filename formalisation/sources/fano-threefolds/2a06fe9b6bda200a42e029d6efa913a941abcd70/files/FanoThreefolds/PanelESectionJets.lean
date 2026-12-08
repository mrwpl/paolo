import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Quotient.Operations
import StacksFrontier.RingTheory.LocalRing.MaximalIdealSqQuotient
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesCutInjective
import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.JetFinrank
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.ClosedPointsOfProductOverField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
import StacksFrontier.RingTheory.RegularLocalRing.Colimit
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.Basic
import StacksFrontier.RingTheory.ColimitPresentation.FinitePresentation

section

universe u v
namespace FanoThreefolds.PanelE

/-- At a rational point with four-dimensional first jet algebra, equations cutting a
scheme of length at most two have at least two linearly independent first jets. The span
is formed over the original field and uses the individual supplied equations. -/
theorem two_le_equationJetRank_of_colength_two {k : Type u} [Field k]
    {R : Type v} [CommRing R] [Algebra k R] (m : Ideal R)
    (rational : ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ m)
    (four : 4 ≤ Module.finrank k (R ⧸ m ^ 2)) {ι : Type*}
    (f : ι → R) (point : ∀ i, f i ∈ m)
    [Module.Finite k (R ⧸ Ideal.span (Set.range f))]
    (two : Module.finrank k (R ⧸ Ideal.span (Set.range f)) ≤ 2) :
    2 ≤ Module.finrank k
      (Submodule.span k (Set.range fun i => Ideal.Quotient.mk (m ^ 2) (f i))) := by
  let I := Ideal.span (Set.range f)
  let T := R ⧸ m ^ 2
  let π : R →ₐ[k] T := Ideal.Quotient.mkₐ k (m ^ 2)
  let W := Submodule.span k (Set.range fun i => π (f i))
  have inside : I ≤ m := Ideal.span_le.mpr (Set.range_subset_iff.mpr point)
  have spanImages (x : R) (hx : x ∈ I) : π x ∈ W := by
    change x ∈ Submodule.span R (Set.range f) at hx
    induction hx using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => simpa only [map_zero] using W.zero_mem
    | add a b _ _ ha hb => simpa only [map_add] using W.add_mem ha hb
    | smul a x hx ih =>
      obtain ⟨c,hc⟩ := rational a
      have zero : π ((a - algebraMap k R c) * x) = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [pow_two]
        exact Ideal.mul_mem_mul hc (inside hx)
      rw [sub_mul,map_sub,sub_eq_zero] at zero
      have coeff : π (a*x) = c • π x := zero.trans (by rw [map_mul,π.commutes,Algebra.smul_def])
      change π (a * x) ∈ W
      rw [coeff]
      exact W.smul_mem c ih
  let p := W.mkQ.comp π.toLinearMap
  have kill : I.restrictScalars k ≤ LinearMap.ker p := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero W).mpr (spanImages x hx)
  let φ := (I.restrictScalars k).liftQ p kill
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨z,rfl⟩ := W.mkQ_surjective y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (m ^ 2) z
    exact ⟨Submodule.Quotient.mk x,rfl⟩
  let e := Submodule.Quotient.restrictScalarsEquiv k I
  letI : Module.Finite k (R ⧸ I.restrictScalars k) := Module.Finite.equiv e.symm
  have bound := LinearMap.finrank_le_finrank_of_surjective surj
  change Module.finrank k (T ⧸ W) ≤ Module.finrank k (R ⧸ I.restrictScalars k) at bound
  rw [e.finrank_eq] at bound
  letI : Module.Finite k T := Module.finite_of_finrank_pos (by change 0 < Module.finrank k (R ⧸ m ^ 2); omega)
  have total := W.finrank_quotient_add_finrank
  change 4 ≤ Module.finrank k T at four
  change Module.finrank k (R ⧸ I) ≤ 2 at two
  change 2 ≤ Module.finrank k W
  omega

/-- The first jet algebra has the required dimension at a three-dimensional smooth
rational point, expressed by its cotangent dimension and its residue degree. -/
theorem four_jets_of_tangent_three {k : Type u} [Field k] {R : Type v}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]
    [Module.Finite k (IsLocalRing.ResidueField R)]
    (cotangent : Module.finrank k (IsLocalRing.CotangentSpace R) = 3)
    (rational : Module.finrank k (IsLocalRing.ResidueField R) = 1) :
    Module.finrank k (R ⧸ IsLocalRing.maximalIdeal R ^ 2) = 4 := by
  rw [Stacks.LocalRing.MaximalIdealSq.finrank_quotient_maximalIdeal_sq k R,cotangent,rational]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite IsLocalRing
open Stacks.ImmersionEvaluationSurjective (baseGerm)
open Stacks.StalkJet (jetQuotient)
open Stacks.Chow.BertiniChain (familyCut)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Each actual local ring in a finite scheme has original-field dimension at most the
dimension of its global functions, including when the scheme is nonreduced. -/
theorem finiteCut_stalkRank_le {k : Type u} [Field k] {T : Scheme.{u}}
    (q : T ⟶ Spec (.of k)) [IsFinite q] (z : T) :
    letI : Algebra k (T.presheaf.stalk z) := (baseGerm q z).toAlgebra
    Module.finrank k (T.presheaf.stalk z) ≤
      Module.finrank k (cohomologyOverField k q (SheafOfModules.unit T.ringCatSheaf) 0) := by
  classical
  letI : Algebra k Γ(T,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra
  letI : ∀ (x : T), Algebra k (T.presheaf.stalk x) := fun x => (baseGerm q x).toAlgebra
  letI : Finite T := finite_of_isFinite_over_field k q
  letI := Fintype.ofFinite T
  let d := fun x : T => Module.finrank k (T.presheaf.stalk x)
  have sum := finrank_globalSections_eq_finsum_finrank_stalk k q
  change Module.finrank k Γ(T,⊤) = ∑ᶠ x : T, d x at sum
  rw [finsum_eq_sum_of_fintype] at sum
  change d z ≤ _
  rw [finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k q,sum]
  exact Finset.single_le_sum (fun x _ => Nat.zero_le (d x)) (Finset.mem_univ z)

private noncomputable def cutStalkAlg {k : Type u} [Field k] {X T : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (j : T ⟶ X) (z : T) :
    letI : Algebra k (X.presheaf.stalk (j z)) := (baseGerm s (j z)).toAlgebra
    letI : Algebra k (T.presheaf.stalk z) := (baseGerm (j ≫ s) z).toAlgebra
    X.presheaf.stalk (j z) →ₐ[k] T.presheaf.stalk z := by
  letI : Algebra k (X.presheaf.stalk (j z)) := (baseGerm s (j z)).toAlgebra
  letI : Algebra k (T.presheaf.stalk z) := (baseGerm (j ≫ s) z).toAlgebra
  refine { (j.stalkMap z).hom with commutes' := ?_ }
  intro c
  change j.stalkMap z (X.presheaf.germ ⊤ (j z) (by simp)
    (s.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = _
  rw [Scheme.Hom.germ_stalkMap_apply] <;> rfl

private theorem ambientJetRank {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IrreducibleSpace X] (s : X ⟶ Spec (.of k)) [Smooth s]
    (dim : topologicalKrullDim X = 3) (x : X) (closed : IsClosed ({x} : Set X)) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
    Module.finrank k (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ 2) = 4 := by
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  letI : Module k (jetQuotient X x) := Module.compHom _ (baseGerm s x)
  letI : IsScalarTower k (X.presheaf.stalk x) (jetQuotient X x) :=
    ⟨fun c r m => mul_smul (baseGerm s x c) r m⟩
  let e : jetQuotient X x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ 2) :=
    Submodule.quotEquivOfEq _ _ (by simp)
  have dx : topologicalKrullDimAt X x = (3 : ℕ) :=
    (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s x).symm.trans dim
  exact (e.restrictScalars k).finrank_eq.symm.trans
    (Stacks.JetFinrank.finrank_jetQuotient_of_isClosed s x closed dx)

/-- Any family of sections whose common zero scheme on a smooth threefold has length at
most two has first-jet rank at least two at each of its points. The morphism `j` presents
the specified scheme-theoretic intersection over the ambient scheme. Local equations are
the germs of the actual sections in any affine frame. -/
theorem finiteFamilyCut_two_le_jetRank {k : Type u} [Field k] [IsAlgClosed k]
    {X T : Scheme.{u}} [IrreducibleSpace X] (s : X ⟶ Spec (.of k)) [Smooth s]
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    {ι : Type*} (v : ι → Γ(A,⊤)) (j : T ⟶ X) [IsClosedImmersion j]
    (equations : j.ker = familyCut A v) [IsFinite (j ≫ s)]
    (two : Module.finrank k (cohomologyOverField k (j ≫ s) (SheafOfModules.unit T.ringCatSheaf) 0) ≤ 2)
    (z : T) (U : X.affineOpens) (hx : j z ∈ U.1) (e : Γ(A,U.1) ≃ₗ[Γ(X,U.1)] Γ(X,U.1)) :
    let R := X.presheaf.stalk (j z)
    letI : Algebra k R := (baseGerm s (j z)).toAlgebra
    let c := fun a : ι => (X.presheaf.germ U.1 (j z) hx).hom (e (A.presheaf.map (homOfLE le_top).op (v a)))
    2 ≤ Module.finrank k (Submodule.span k (Set.range fun a => Ideal.Quotient.mk (maximalIdeal R ^ 2) (c a))) := by
  let R := X.presheaf.stalk (j z)
  let B := T.presheaf.stalk z
  letI : Algebra k R := (baseGerm s (j z)).toAlgebra
  letI : Algebra k B := (baseGerm (j ≫ s) z).toAlgebra
  let c := fun a : ι => (X.presheaf.germ U.1 (j z) hx).hom (e (A.presheaf.map (homOfLE le_top).op (v a)))
  let I := Ideal.span (Set.range c)
  let φ := cutStalkAlg s j z
  have hk : RingHom.ker φ.toRingHom = I := by
    change RingHom.ker (j.stalkMap z).hom = _
    rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion j z,equations]
    exact Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A v (j z) U hx e
  let iso : (R ⧸ I) ≃ₐ[k] B := (Ideal.quotientEquivAlgOfEq k hk.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := φ) (j.stalkMap_surjective z))
  letI : Module.Finite k B := finite_stalk_of_isFinite_over_field k (j ≫ s) z
  letI : Module.Finite k (R ⧸ I) := Module.Finite.equiv iso.symm.toLinearEquiv
  have closed : IsClosed ({j z} : Set X) := by
    simpa only [Set.image_singleton] using j.isClosedMap ({z} : Set T)
      (isClosed_singleton_of_isFinite_of_subsingleton (j ≫ s) z)
  have rational : ∀ r : R, ∃ b : k, r - algebraMap k R b ∈ maximalIdeal R := by
    intro r
    have surj : Function.Surjective (algebraMap k (ResidueField R)) :=
      (bijective_algebraMap_residueField_of_isClosed s (j z) closed).2
    obtain ⟨b,hb⟩ := surj (residue R r)
    refine ⟨b,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change algebraMap R (ResidueField R) (r - algebraMap k R b) = 0
    rw [map_sub,← IsScalarTower.algebraMap_apply k R (ResidueField R),hb]
    exact sub_self _
  have inside : I ≤ maximalIdeal R := hk ▸ IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ.toRingHom)
  apply two_le_equationJetRank_of_colength_two (maximalIdeal R) rational
    (ambientJetRank s dim (j z) closed).ge c
    (fun a => inside (Ideal.subset_span (Set.mem_range_self a)))
  exact iso.toLinearEquiv.finrank_eq.le.trans ((finiteCut_stalkRank_le (j ≫ s) z).trans two)

end FanoThreefolds.PanelE

end

section

open Submodule

universe u v w
namespace FanoThreefolds.PanelE

/-- A line of vectors meets a linear subspace in at most one parameter unless both of
its defining vectors belong to the subspace. -/
private theorem badPairCoefficient {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (W : Submodule k V) (x y : V) (h : ¬ (x ∈ W ∧ y ∈ W)) :
    {a : k | x - a • y ∈ W}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  have diff : x - a • y - (x - b • y) = (b-a) • y := by rw [sub_smul]; abel
  have hy : y ∈ W := (W.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hab)))).mp
    (diff ▸ W.sub_mem ha hb)
  exact h ⟨by simpa only [sub_add_cancel] using W.add_mem ha (W.smul_mem a hy),hy⟩

private theorem not_all_jets_in_line {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (l : Fin 3 → V) (rank : 2 ≤ Module.finrank k (Submodule.span k (Set.range l))) (x : V) :
    ¬ ∀ i, l i ∈ k ∙ x := by
  classical
  intro h
  have incl : span k (Set.range l) ≤ k ∙ x := span_le.mpr (Set.range_subset_iff.mpr h)
  have ub : Module.finrank k (k ∙ x) ≤ 1 := by
    simpa using (finrank_span_le_card ({x} : Set V) (R := k))
  have lb := rank.trans (Submodule.finrank_mono incl)
  omega

/-- On every dense polynomial open of the original affine parameter plane one can
choose a pair of cuts from the same three sections whose first jets are independent
simultaneously at the finitely many base points. The denominator is the third section. -/
theorem exists_pairParameters_independentJets {k : Type u} [Field k] [Infinite k]
    {Z : Type v} [Finite Z] (V : Z → Type w) [∀ z, AddCommGroup (V z)] [∀ z, Module k (V z)]
    (l : ∀ z, Fin 3 → V z) (rank : ∀ z, 2 ≤ Module.finrank k (span k (Set.range (l z))))
    (P : Polynomial (Polynomial k)) (hp : P ≠ 0) :
    ∃ a b : k, (P.map (Polynomial.evalRingHom a)).eval b ≠ 0 ∧
      ∀ z, l z 0 - a • l z 2 ≠ 0 ∧ l z 1 - b • l z 2 ∉ k ∙ (l z 0 - a • l z 2) := by
  classical
  obtain ⟨n,hn⟩ : ∃ n, P.coeff n ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.ext (fun i => by simpa using h i))
  let first := fun z : Z => {a : k | l z 0 - a • l z 2 ∈ (⊥ : Submodule k (V z))}
  have firstFinite (z : Z) : (first z).Finite := by
    apply (badPairCoefficient (⊥ : Submodule k (V z)) (l z 0) (l z 2) ?_).finite
    rintro ⟨h0,h2⟩
    apply not_all_jets_in_line (l z) (rank z) (l z 1)
    have zero₀ : l z 0 = 0 := (Submodule.mem_bot k).mp h0
    have zero₂ : l z 2 = 0 := (Submodule.mem_bot k).mp h2
    intro i
    fin_cases i
    · change l z 0 ∈ k ∙ l z 1
      rw [zero₀]
      exact (k ∙ l z 1).zero_mem
    · exact mem_span_singleton_self _
    · change l z 2 ∈ k ∙ l z 1
      rw [zero₂]
      exact (k ∙ l z 1).zero_mem
  obtain ⟨a,ha⟩ := ((Polynomial.finite_setOfPred_isRoot hn).union (Set.finite_iUnion firstFinite)).exists_notMem
  have ha' : (P.coeff n).eval a ≠ 0 := fun e => ha (Or.inl e)
  let Q := P.map (Polynomial.evalRingHom a)
  have hQ : Q ≠ 0 := by
    intro e
    apply ha'
    simpa [Q, Polynomial.coeff_map] using congrArg (fun q : Polynomial k => q.coeff n) e
  let W (z : Z) := k ∙ (l z 0 - a • l z 2)
  let second := fun z : Z => {b : k | l z 1 - b • l z 2 ∈ W z}
  have secondFinite (z : Z) : (second z).Finite := by
    apply (badPairCoefficient (W z) (l z 1) (l z 2) ?_).finite
    rintro ⟨h1,h2⟩
    apply not_all_jets_in_line (l z) (rank z) (l z 0 - a • l z 2)
    intro i
    fin_cases i
    · have hx : l z 0 - a • l z 2 ∈ W z := mem_span_singleton_self _
      change l z 0 ∈ W z
      simpa only [sub_add_cancel] using (W z).add_mem hx ((W z).smul_mem a h2)
    · exact h1
    · exact h2
  obtain ⟨b,hb⟩ := ((Polynomial.finite_setOfPred_isRoot hQ).union (Set.finite_iUnion secondFinite)).exists_notMem
  refine ⟨a,b,(fun e => hb (Or.inl e)),fun z => ⟨?_,?_⟩⟩
  · exact fun e => ha (Or.inr (Set.mem_iUnion.mpr ⟨z,(Submodule.mem_bot k).mpr e⟩))
  · exact fun e => hb (Or.inr (Set.mem_iUnion.mpr ⟨z,e⟩))

end FanoThreefolds.PanelE

end

section

open IsLocalRing Submodule
universe u v w
namespace FanoThreefolds.PanelE

/-- At an original rational point, two independent first jets in a regular local ring
cut a regular local ring. The target can be the actual stalk of a two-section cut. -/
theorem regularLocal_of_pairJets {k : Type u} [Field k] {R : Type v} [CommRing R]
    [IsRegularLocalRing R] [Algebra k R] {B : Type w} [CommRing B]
    (rational : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ maximalIdeal R)
    (φ : R →+* B) (surj : Function.Surjective φ) (x y : R)
    (hx : x ∈ maximalIdeal R) (hy : y ∈ maximalIdeal R)
    (ker : RingHom.ker φ = Ideal.span {x} ⊔ Ideal.span {y})
    (first : Ideal.Quotient.mk (maximalIdeal R ^ 2) x ≠ 0)
    (second : Ideal.Quotient.mk (maximalIdeal R ^ 2) y ∉ k ∙ (Ideal.Quotient.mk (maximalIdeal R ^ 2) x)) :
    IsRegularLocalRing B := by
  let m := maximalIdeal R
  let I := Ideal.span {x}
  let J := Ideal.span {y}
  let q := Ideal.Quotient.mk I
  let π := Ideal.Quotient.mkₐ k (m ^ 2)
  letI : IsRegularLocalRing (R ⧸ I) :=
    Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton hx
      (fun h => first (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have qm : m.map q = maximalIdeal (R ⧸ I) := map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective
  have qy : q y ∈ maximalIdeal (R ⧸ I) := qm ▸ Ideal.mem_map_of_mem q hy
  have qy' : q y ∉ maximalIdeal (R ⧸ I) ^ 2 := by
    intro bad
    rw [← qm,← Ideal.map_pow] at bad
    change y ∈ ((m ^ 2).map q).comap q at bad
    have hk : RingHom.ker q = I := Ideal.mk_ker
    rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,hk,sup_comm] at bad
    obtain ⟨r,p,hp,e⟩ := Ideal.mem_span_singleton_sup.mp bad
    obtain ⟨c,hc⟩ := rational r
    have coeff : π (r*x) = c • π x := by
      have h : π ((r - algebraMap k R c)*x) = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [pow_two]
        exact Ideal.mul_mem_mul hc hx
      rw [sub_mul,map_sub,sub_eq_zero] at h
      exact h.trans (by rw [map_mul,π.commutes,Algebra.smul_def])
    apply second
    change π y ∈ k ∙ (π x)
    have zero : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw [← e,map_add,zero,add_zero,coeff]
    exact (k ∙ π x).smul_mem c (Submodule.mem_span_singleton_self _)
  have hJ : J.map q = Ideal.span {q y} := by simp only [J, Ideal.map_span, Set.image_singleton]
  letI : IsRegularLocalRing ((R ⧸ I) ⧸ J.map q) := by
    rw [hJ]
    exact Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton qy qy'
  exact IsRegularLocalRing.of_ringEquiv (((DoubleQuot.quotQuotEquivQuotSup I J).trans
    (Ideal.quotEquivOfEq ker.symm)).trans (RingHom.quotientKerEquivOfSurjective surj))

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory MvPolynomial

universe u
namespace FanoThreefolds.PanelE

/-- On an affine chart, the simultaneous equations `rᵢ − aᵢ` cut the actual pullback of
the affine-coordinate map along the original-field point `a`. This holds as schemes,
including for nonreduced intersections. -/
theorem affinePairCut_isPullback {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (r : Fin 2 → R) (a : Fin 2 → k) :
    let J := Ideal.span (Set.range fun i => r i - algebraMap k R (a i))
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (R ⧸ J))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) r).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))) := by
  let J := Ideal.span (Set.range fun i => r i - algebraMap k R (a i))
  let q := Ideal.Quotient.mk J
  let v := MvPolynomial.aeval (R := k) r
  have var (i : Fin 2) : q (r i) = q (algebraMap k R (a i)) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i,rfl⟩)
  have comm : (algebraMap k (R ⧸ J)).comp (MvPolynomial.eval a) = q.comp v.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change algebraMap k (R ⧸ J) (MvPolynomial.eval a (C c)) = q (v (C c))
      rw [eval_C,aeval_C]
      rfl
    · intro j
      change algebraMap k (R ⧸ J) (MvPolynomial.eval a (X j)) = q (v (X j))
      rw [eval_X,aeval_X]
      exact (var j).symm
  have ker : RingHom.ker q = (RingHom.ker (MvPolynomial.eval a)).map v.toRingHom := by
    rw [Ideal.mk_ker,MvPolynomial.ker_eval_eq_span_X_sub_C,Ideal.map_span,← Set.range_comp']
    change Ideal.span _ = Ideal.span (Set.range fun i => v (X i - C (a i)))
    simp only [map_sub, v, aeval_X, aeval_C,J]
  apply IsPullback.flip
  apply isPullback_SpecMap_of_isPushout
  apply Stacks.ColimitPresentation.FiniteStage.isPushout_of_surjective
  · exact CommRingCat.hom_ext comm
  · exact fun c => ⟨C c,MvPolynomial.eval_C c⟩
  · exact Ideal.Quotient.mk_surjective
  · exact ker

end FanoThreefolds.PanelE

end
