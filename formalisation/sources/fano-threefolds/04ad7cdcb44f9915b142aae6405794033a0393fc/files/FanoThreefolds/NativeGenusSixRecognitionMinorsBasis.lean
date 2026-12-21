import FanoThreefolds.NativeGenusSixRecognitionPencilIntersection
import FanoThreefolds.NativeGenusSixRecognitionMixedLift

/-! A free four-dimensional space of ternary quadrics admits a basis
consisting of a complementary quadric and three signed minors. Lift the
basis and both row relations at the original mark. -/

open Module MvPolynomial
open scoped Pointwise

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition

variable {k : Type u} [Field k] {W : Submodule k (PlaneRing k)}

namespace Ternary

variable {l m a b : PlaneRing k}

private theorem full_row {A : Ternary k} (nl : l ≠ 0) (out : m ∉ Submodule.span k {l})
    (hl : l ∈ supportSpace A) (hm : m ∈ supportSpace A) {x : PlaneRing k}
    (hx : x ∈ supportSpace A) (off : x ∉ Submodule.span k {m,l}) :
    LinearIndependent k A := by
  have strict : Submodule.span k {m,l} < supportSpace A :=
    lt_of_le_not_ge (span_le_two hm hl) (fun le => off (le hx))
  have : FiniteDimensional k (supportSpace A) :=
    FiniteDimensional.span_of_finite k (Set.finite_range A)
  have d := Submodule.finrank_lt_finrank_of_lt strict
  rw [span_pair_rank nl out] at d
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card (Fin 3) ≤ finrank k (supportSpace A)
  rw [Fintype.card_fin]
  exact d

private theorem binary_rows (c : Chain W l m a b) (ha : a ∈ Submodule.span k {m,l})
    (hb : b ∈ Submodule.span k {m,l}) :
    ∃ A B, MinorRows W A B := by
  let F : Ternary k := ![l*l,l*m,m*m]
  let S := supportSpace F
  have : FiniteDimensional k S := FiniteDimensional.span_of_finite k (Set.finite_range F)
  have w0 : l*l ∈ S := Submodule.subset_span ⟨0,rfl⟩
  have w1 : l*m ∈ S := Submodule.subset_span ⟨1,rfl⟩
  have w2 : m*m ∈ S := Submodule.subset_span ⟨2,rfl⟩
  have inc : supportSpace ![l*a,l*m,m*b] ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · change l*a ∈ S
      obtain ⟨r,t,e⟩ := Submodule.mem_span_pair.mp ha
      rw [← e,mul_add,mul_smul_comm,mul_smul_comm]
      exact S.add_mem (S.smul_mem r w1) (S.smul_mem t w0)
    · exact w1
    · change m*b ∈ S
      obtain ⟨r,t,e⟩ := Submodule.mem_span_pair.mp hb
      rw [← e,mul_add,mul_smul_comm,mul_smul_comm,mul_comm m l]
      exact S.add_mem (S.smul_mem r w2) (S.smul_mem t w1)
  have old : finrank k (supportSpace ![l*a,l*m,m*b]) = 3 :=
    (finrank_span_eq_card c.independent).trans (Fintype.card_fin 3)
  have high : finrank k S ≤ 3 := (finrank_range_le_card (R := k) F).trans_eq (Fintype.card_fin 3)
  have eq := Submodule.eq_of_le_of_finrank_le inc (high.trans old.ge)
  have sub : S ≤ W := eq.ge.trans (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact c.entries i))
  have ind : LinearIndependent k F := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 3) = finrank k S
    rw [← eq,old,Fintype.card_fin]
  let A : Ternary k := ![m,-l,0]
  let B : Ternary k := ![0,m,-l]
  have minors : signedMinors A B = F := by
    funext i
    fin_cases i <;> simp [A,B,F,signedMinors] <;> ring
  have hn := (Forms k 1).neg_mem c.left
  have hz := (Forms k 1).zero_mem
  refine ⟨A,B,?_,?_,?_,?_,Or.inr ⟨l,c.left,m,c.right,c.nz,c.outside,rfl,rfl⟩⟩
  · intro i
    fin_cases i
    · exact c.right
    · exact hn
    · exact hz
  · intro i
    fin_cases i
    · exact hz
    · exact c.right
    · exact hn
  · rw [minors]
    exact fun i => sub (Submodule.subset_span (Set.mem_range_self i))
  · rwa [minors]

set_option maxHeartbeats 500000 in
private theorem rows_of_chain [CharZero k] (c : Chain W l m a b) :
    ∃ A B, MinorRows W A B := by
  let E := Submodule.span k {m,l}
  let B : Ternary k := ![0,b,-l]
  have hb (i) : B i ∈ Forms k 1 := by
    fin_cases i
    · exact (Forms k 1).zero_mem
    · exact c.last
    · exact (Forms k 1).neg_mem c.left
  by_cases pos : b - a ∈ E
  · by_cases neg : -b - a ∈ E
    · have h : (2 : k) • b ∈ E := by
        rw [two_smul,show b+b = (b-a)-(-b-a) by abel]
        exact E.sub_mem pos neg
      have bb : b ∈ E := by
        have h' := E.smul_mem (2 : k)⁻¹ h
        rwa [inv_smul_smul₀ (by norm_num : (2 : k) ≠ 0)] at h'
      have aa : a ∈ E := (E.sub_mem_iff_right bb).mp pos
      exact binary_rows c aa bb
    · let A : Ternary k := ![m,-b-a,l]
      have minors : signedMinors A B = ![l*a,l*m,m*b] := by
        funext i
        fin_cases i <;> simp [A,B,signedMinors] <;> ring
      have ind : LinearIndependent k A :=
        full_row c.nz c.outside (Submodule.subset_span ⟨2,rfl⟩)
          (Submodule.subset_span ⟨0,rfl⟩) (Submodule.subset_span ⟨1,rfl⟩) neg
      refine ⟨A,B,?_,hb,?_,?_,Or.inl ind⟩
      · intro i
        fin_cases i
        · exact c.right
        · exact (Forms k 1).sub_mem ((Forms k 1).neg_mem c.last) c.first
        · exact c.left
      · rw [minors]
        exact c.entries
      · rw [minors]
        exact c.independent
  · let A : Ternary k := ![m,b-a,-l]
    have minors : signedMinors A B = ![l*a,l*m,m*b] := by
      funext i
      fin_cases i <;> simp [A,B,signedMinors] <;> ring
    have hl : l ∈ supportSpace A := by
      have h : -l ∈ supportSpace A := Submodule.subset_span ⟨2,rfl⟩
      simpa only [neg_neg] using (supportSpace A).neg_mem h
    have ind : LinearIndependent k A :=
      full_row c.nz c.outside hl (Submodule.subset_span ⟨0,rfl⟩)
        (Submodule.subset_span ⟨1,rfl⟩) pos
    refine ⟨A,B,?_,hb,?_,?_,Or.inl ind⟩
    · intro i
      fin_cases i
      · exact c.right
      · exact (Forms k 1).sub_mem c.last c.first
      · exact (Forms k 1).neg_mem c.left
    · rw [minors]
      exact c.entries
    · rw [minors]
      exact c.independent

end Ternary

variable [CharZero k] [IsAlgClosed k]

/-- Three of a basis of four free quadrics are the signed minors of a
two-row matrix of linear forms, in either of the two indicated positions. -/
theorem minors_basis (incl : W ≤ Forms k 2) (dim : finrank k W = 4) (free : FreeQuadrics W) :
    ∃ (A B : Ternary k) (q : PlaneRing k), MinorRows W A B ∧ q ∈ W ∧
      LinearIndependent k (Fin.cons q (signedMinors A B) : Fin 4 → PlaneRing k) := by
  have rows : ∃ A B, MinorRows W A B := by
    rcases Ternary.rows_or_chain incl dim free with good | ⟨l,m,a,b,c⟩
    · exact good
    · exact Ternary.rows_of_chain c
  obtain ⟨A,B,h⟩ := rows
  have d : finrank k (Ternary.supportSpace (signedMinors A B)) = 3 :=
    (finrank_span_eq_card h.independent).trans (Fintype.card_fin 3)
  have : FiniteDimensional k (Ternary.supportSpace (signedMinors A B)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range (signedMinors A B))
  obtain ⟨q,hq,out⟩ := Ternary.outside W (Ternary.supportSpace (signedMinors A B))
    (by rw [d,dim]; decide)
  exact ⟨A,B,q,h,hq,linearIndependent_finCons.mpr ⟨h.independent,out⟩⟩

variable {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ}
  {x : Fin 3 → R} {y : Fin 4 → R} {A B : Ternary k}

theorem ChartOrders.minor_basis (o : ChartOrders V ρ) (f : Frame ρ)
    (free : FreeQuadrics (f.leading V 2)) :
    ∃ (A B : Ternary k) (x : Fin 3 → R) (y : Fin 4 → R),
      MinorRows (f.leading V 2) A B ∧ JetBasis V f x y ∧
      ∀ i : Fin 3, f.lead 2 (y i.succ) = signedMinors A B i := by
  obtain ⟨A,B,q,h,hq,lin⟩ := minors_basis (f.leading_le V 2) (o.leading_second f) free
  let z : Fin 4 → PlaneRing k := Fin.cons q (signedMinors A B)
  have mem (i) : z i ∈ f.leading V 2 := by
    cases i using Fin.cases with
    | zero => exact hq
    | succ i => exact h.entries i
  obtain ⟨x,y,S,eq⟩ := o.lift_basis f free z mem lin
  exact ⟨A,B,x,y,h,S,fun i => eq i.succ⟩

/-- A nonzero common zero of the three minors never annihilates the
complementary leading quadric. -/
theorem JetBasis.complement_nonzero (S : JetBasis V f x y)
    (p : Fin 3 → k) (np : p ≠ 0)
    (van : ∀ i : Fin 3, aeval p (f.lead 2 (y i.succ)) = 0) :
    aeval p (f.lead 2 (y 0)) ≠ 0 := by
  intro zero
  have sub : f.leading V 2 ≤ LinearMap.ker (aeval (R := k) p).toLinearMap := by
    rw [← S.leading_span,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact zero
    | succ i => exact van i
  exact np (S.free p (fun z hz => sub hz))

/-- The first row spans the whole coordinate system, or both rows
vanish in a common direction where the fourth quadric is nonzero. -/
theorem JetBasis.first_or_binary (S : JetBasis V f x y)
    (h : MinorRows (f.leading V 2) A B)
    (eq : ∀ i : Fin 3, f.lead 2 (y i.succ) = signedMinors A B i) :
    Ternary.supportSpace A = Forms k 1 ∨
      ∃ p : Fin 3 → k, p ≠ 0 ∧ (∀ i, aeval p (A i) = 0) ∧ (∀ i, aeval p (B i) = 0) ∧
        aeval p (f.lead 2 (y 0)) ≠ 0 := by
  rcases h.position with ind | ⟨l,hl,m,hm,_,_,eA,eB⟩
  · left
    have d : finrank k (Ternary.supportSpace A) = 3 :=
      (finrank_span_eq_card ind).trans (Fintype.card_fin 3)
    exact Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h.left i))
      ((Ternary.line_dim k).le.trans d.ge)
  · obtain ⟨p,np,lp,mp⟩ := Ternary.meet_lines hl hm
    have neg : aeval p (-l) = 0 := by rw [map_neg,lp,neg_zero]
    have zero := map_zero (aeval (R := k) p)
    have av (i) : aeval p (A i) = 0 := by
      rw [eA]
      fin_cases i
      · exact mp
      · exact neg
      · exact zero
    have bv (i) : aeval p (B i) = 0 := by
      rw [eB]
      fin_cases i
      · exact zero
      · exact mp
      · exact neg
    refine Or.inr ⟨p,np,av,bv,S.complement_nonzero p np ?_⟩
    have van (i j r s : Fin 3) : aeval p (A i * B j - A r * B s) = 0 := by
      rw [map_sub,map_mul,map_mul,av,av,zero_mul,zero_mul,sub_zero]
    intro i
    rw [eq]
    fin_cases i
    · exact van 1 2 2 1
    · exact van 2 0 0 2
    · exact van 0 1 1 0

/-- The lifted row is linear in all seven nonpivot coordinates. The
quadratic correction is supported at the complementary coordinate. -/
structure RowLift (V : Submodule k R) {ρ : R →ₐ[k] k} (f : Frame ρ)
    (x : Fin 3 → R) (y : Fin 4 → R) (A : Ternary k) (U : Fin 3 → R) (c : k) : Prop where
  mem : ∀ i, U i ∈ orderSpace V ρ 1
  leading : ∀ i, f.lead 1 (U i) = A i
  correction : ∀ i, aeval x (A i) - U i ∈ orderSpace V ρ 2
  relation : ∑ i, U i * y i.succ = c • (y 0)^2

/-- Lift the two syzygies for the chosen signed minors. -/
theorem JetBasis.lift_minors [IsDomain R] (S : JetBasis V f x y)
    (h : MinorRows (f.leading V 2) A B)
    (eq : ∀ i : Fin 3, f.lead 2 (y i.succ) = signedMinors A B i) :
    ∃ (U T : Fin 3 → R) (c d : k), RowLift V f x y A U c ∧ RowLift V f x y B T d := by
  let a : Fin 3 → Forms k 1 := fun i => ⟨A i,h.left i⟩
  let b : Fin 3 → Forms k 1 := fun i => ⟨B i,h.right i⟩
  have sa : ∑ i : Fin 3, (a i).val * f.lead 2 (y i.succ) = 0 := by
    simp_rw [eq]
    exact signedMinors_left A B
  have sb : ∑ i : Fin 3, (b i).val * f.lead 2 (y i.succ) = 0 := by
    simp_rw [eq]
    exact signedMinors_right A B
  obtain ⟨U,c,iu,au,cu,ru⟩ := S.lift_row a sa
  obtain ⟨T,d,it,bt,ct,rt⟩ := S.lift_row b sb
  exact ⟨U,T,c,d,⟨iu,au,cu,ru⟩,⟨it,bt,ct,rt⟩⟩

end FanoThreefolds.PanelE.GenusSixRecognition
