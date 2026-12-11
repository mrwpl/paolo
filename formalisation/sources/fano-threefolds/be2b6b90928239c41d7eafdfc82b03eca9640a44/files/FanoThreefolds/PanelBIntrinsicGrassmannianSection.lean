import FanoThreefolds.PanelBDegreeFiveArtinianReduction
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.PanelBRecognitionAlgebra
import FanoThreefolds.PanelBRecognitionSequenceReduction
import StacksFrontier.RingTheory.GradedAlgebra.LiftPresentation
import FanoThreefolds.PanelBRestartRecognitionResolution
import FanoThreefolds.PanelBRestartRecognitionSmoothPfaffians
import FanoThreefolds.PanelBNativeLinearSection

section
section
open Module MvPolynomial
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "A" => homogeneousSubmodule (Fin 7) k
local notation "B" => homogeneousSubmodule (Fin 3) k

theorem regularFour_independent (I : Ideal S) (x₀ x₁ x₂ x₃ : A 1) :
    let J := I ⊔ Ideal.span {x₀.val}
    let K := J ⊔ Ideal.span {x₁.val}
    let U := K ⊔ Ideal.span {x₂.val}
    let V := U ⊔ Ideal.span {x₃.val}
    Nontrivial (S ⧸ V) → IsRegular (Ideal.Quotient.mk I x₀.val) →
      IsRegular (Ideal.Quotient.mk J x₁.val) → IsRegular (Ideal.Quotient.mk K x₂.val) →
      IsRegular (Ideal.Quotient.mk U x₃.val) →
      LinearIndependent k (![x₀,x₁,x₂,x₃] : Fin 4 → A 1) := by
  classical
  intro J K U V nt r₀ r₁ r₂ r₃
  letI : Nontrivial (S ⧸ V) := nt
  have iJ : I ≤ J := le_sup_left
  have jK : J ≤ K := le_sup_left
  have kU : K ≤ U := le_sup_left
  have uV : U ≤ V := le_sup_left
  letI : Nontrivial (S ⧸ U) := (Ideal.Quotient.factor_surjective uV).nontrivial
  letI : Nontrivial (S ⧸ K) := (Ideal.Quotient.factor_surjective kU).nontrivial
  letI : Nontrivial (S ⧸ J) := (Ideal.Quotient.factor_surjective jK).nontrivial
  letI : Nontrivial (S ⧸ I) := (Ideal.Quotient.factor_surjective iJ).nontrivial
  have m₀ : x₀.val ∈ J := (le_sup_right : Ideal.span {x₀.val} ≤ J) (Ideal.mem_span_singleton_self _)
  have m₁ : x₁.val ∈ K := (le_sup_right : Ideal.span {x₁.val} ≤ K) (Ideal.mem_span_singleton_self _)
  have m₂ : x₂.val ∈ U := (le_sup_right : Ideal.span {x₂.val} ≤ U) (Ideal.mem_span_singleton_self _)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have relation (P : Ideal S) :
      c 0 • Ideal.Quotient.mk P x₀.val + (c 1 • Ideal.Quotient.mk P x₁.val +
      (c 2 • Ideal.Quotient.mk P x₂.val + c 3 • Ideal.Quotient.mk P x₃.val))=0 := by
    let g := ((Ideal.Quotient.mkₐ k P).toLinearMap.comp (A 1).subtype)
    have h : g (∑ i : Fin 4, c i • ((![x₀,x₁,x₂,x₃] : Fin 4 → A 1) i)) = g 0 :=
      congrArg (fun z : A 1 => g z) hc
    rw [map_sum,map_zero] at h
    simp only [map_smul] at h
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    have app (p : A 1) : g p = Ideal.Quotient.mk P p.val := rfl
    change c 0 • g x₀ + (c 1 • g x₁ + (c 2 • g x₂ + c 3 • g x₃)) = 0 at h
    rw [app x₀,app x₁,app x₂,app x₃] at h
    exact h
  have c₃ : c 3=0 := by
    have h := relation U
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (kU (jK m₀)),Ideal.Quotient.eq_zero_iff_mem.mpr (kU m₁),
      Ideal.Quotient.eq_zero_iff_mem.mpr m₂,smul_zero,smul_zero,smul_zero,zero_add,zero_add,zero_add] at h
    exact (smul_eq_zero.mp h).resolve_right r₃.left.ne_zero
  have c₂ : c 2=0 := by
    have h := relation K
    simp only [Ideal.Quotient.eq_zero_iff_mem.mpr (jK m₀),Ideal.Quotient.eq_zero_iff_mem.mpr m₁,c₃,
      zero_smul,smul_zero,zero_add,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right r₂.left.ne_zero
  have c₁ : c 1=0 := by
    have h := relation J
    simp only [Ideal.Quotient.eq_zero_iff_mem.mpr m₀,c₃,c₂,zero_smul,smul_zero,zero_add,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right r₁.left.ne_zero
  have c₀ : c 0=0 := by
    have h := relation I
    simp only [c₁,c₂,c₃,zero_smul,zero_add,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right r₀.left.ne_zero
  fin_cases i <;> assumption

/-- The three normalized forms on the cut really are free polynomial
coordinates on the ambient quotient by the four parameters. The displayed
graded polynomial substitution kills precisely the four ambient linear
equations and carries the three selected forms to the three variables. -/
theorem ternary_substitution_of_parameters (V : Ideal S) (x : Fin 4 → A 1) (y : Fin 3 → A 1)
    (lr : LinearIndependent k x) (zero : ∀ i, (x i).val ∈ V)
    (rank : Module.finrank k (polynomialQuotientPiece V 1)=3)
    (ind : LinearIndependent k (fun i => quotientForm V 1 (y i))) :
    ∃ b : Fin 7 → B 1, (∀ i, LinearSection.substitution b (y i).val=X i) ∧
      Function.Surjective (LinearSection.substitution b) ∧
      RingHom.ker (LinearSection.substitution b).toRingHom=Ideal.span (Set.range fun i => (x i).val) := by
  classical
  let D := polynomialQuotientPiece V 1
  let U := basisOfLinearIndependentOfCardEqFinrank' _ ind (by simpa using rank.symm)
  let T := LinearSection.variableBasis k 2
  let e : D ≃ₗ[k] B 1 := U.equiv T (Equiv.refl (Fin 3))
  let π := quotientForm V 1
  let g := e.toLinearMap.comp π
  let b := fun i => g (LinearSection.variableForm k 6 i)
  have on : LinearSection.linearPart b=g := by
    apply (LinearSection.variableBasis k 6).ext
    intro i
    rw [LinearSection.variableBasis_apply,LinearSection.linearPart_variable]
  have onto : Function.Surjective (LinearSection.linearPart b) := by
    rw [on]
    exact e.surjective.comp (quotientForm_onto V 1)
  have span : Submodule.span k (Set.range x)=LinearMap.ker (LinearSection.linearPart b) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [on]
      have eq : π (x i)=0 := Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (zero i))
      exact (congrArg (fun z : D => e.toLinearMap z) eq).trans e.toLinearMap.map_zero
    · letI : Module.Finite k (A 1) := Module.Finite.of_basis (LinearSection.variableBasis k 6)
      letI : Module.Finite k (B 1) := Module.Finite.of_basis T
      have h7 : Module.finrank k (A 1)=7 := by simpa using Module.finrank_eq_card_basis (LinearSection.variableBasis k 6)
      have h3 : Module.finrank k (B 1)=3 := by simpa using Module.finrank_eq_card_basis T
      have calcRank := (LinearSection.linearPart b).finrank_range_add_finrank_ker
      have rangeRank : Module.finrank k (LinearMap.range (LinearSection.linearPart b)) = 3 := by
        rw [LinearMap.range_eq_top.mpr onto,finrank_top]
        exact h3
      have sumRank : 3 + Module.finrank k (LinearMap.ker (LinearSection.linearPart b)) = 7 :=
        (congrArg (fun t => t + Module.finrank k (LinearMap.ker (LinearSection.linearPart b)))
          rangeRank.symm).trans (calcRank.trans h7)
      rw [finrank_span_eq_card lr,Fintype.card_fin]
      exact Nat.le_of_add_le_add_left (show 3 + Module.finrank k (LinearMap.ker (LinearSection.linearPart b))
        ≤ 3 + 4 from sumRank.le)
  obtain ⟨c,sc⟩ := LinearSection.exists_splitting b onto
  refine ⟨b,fun i => ?_,fun q => ⟨LinearSection.substitution c q,RingHom.congr_fun sc q⟩,
    LinearSection.polynomial_kernel b onto x span⟩
  have gen : g (y i)=LinearSection.variableForm k 2 i := by
    have base : U i = π (y i) := by
      simp only [U,coe_basisOfLinearIndependentOfCardEqFinrank',π]
    have image : e (U i) = T i := by simp only [e,Module.Basis.equiv_apply,Equiv.refl_apply]
    exact (congrArg (fun z : D => e z) base.symm).trans
      (image.trans (LinearSection.variableBasis_apply k 2 i))
  exact congrArg Subtype.val ((LinearMap.congr_fun on (y i)).trans gen)

end FanoThreefolds.PanelB
end

section
open scoped Pointwise
open MvPolynomial Module
universe u
namespace FanoThreefolds.PanelB.ArtinianModel

variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 3) k
local notation "x" => (X (0 : Fin 3) : S)
local notation "y" => (X (1 : Fin 3) : S)
local notation "z" => (X (2 : Fin 3) : S)

variable (k) in
/-- The ideal generated by the five normalized quadratic equations of the
degree-five Artinian section, over the original field. -/
noncomputable def ternaryIdeal : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span (Set.range (quadraticGenerators x y z))

/-- Every homogeneous form of degree at least three belongs to the five-quadric
ideal. This controls the *whole* Artinian quotient from its quadrics. -/
theorem homogeneous_ge_three_le_ternaryIdeal (n : ℕ) (hn : 3 ≤ n) :
    homogeneousSubmodule (Fin 3) k n ≤ (ternaryIdeal k).restrictScalars k := by
  let J := ternaryIdeal k
  let m := Ideal.Quotient.mk J
  have generator (i : Fin 5) : m (quadraticGenerators x y z i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (show quadraticGenerators x y z i ∈ Ideal.span (Set.range (quadraticGenerators x y z)) from
        Ideal.subset_span (Set.mem_range_self i))
  have xy : m x * m y = 0 := (map_mul m x y).symm.trans (generator 0)
  have xz : m x * m z = 0 := (map_mul m x z).symm.trans (generator 1)
  have yz : m y * m z = 0 := (map_mul m y z).symm.trans (generator 2)
  have xx : m x ^ 2 = m y ^ 2 := sub_eq_zero.mp (by simpa only [map_sub,map_pow] using
    (show m (x^2-y^2)=0 from generator 3))
  have zz : m x ^ 2 = m z ^ 2 := sub_eq_zero.mp (by simpa only [map_sub,map_pow] using
    (show m (x^2-z^2)=0 from generator 4))
  have x3 : m x*m x*m x=0 := by linear_combination (m x)*xx + (m y)*xy
  have y3 : m y*m y*m y=0 := by linear_combination -(m y)*xx + (m x)*xy
  have z3 : m z*m z*m z=0 := by linear_combination -(m z)*zz + (m x)*xz
  have different (a b : Fin 3) (h : a ≠ b) : m (X a) * m (X b) = 0 := by
    fin_cases a <;> fin_cases b
    · exact (h rfl).elim
    · exact xy
    · exact xz
    · exact (mul_comm _ _).trans xy
    · exact (h rfl).elim
    · exact yz
    · exact (mul_comm _ _).trans xz
    · exact (mul_comm _ _).trans yz
    · exact (h rfl).elim
  have pure (a : Fin 3) : m (X a) * m (X a) * m (X a) = 0 := by
    fin_cases a
    · exact x3
    · exact y3
    · exact z3
  have all (a b c : Fin 3) : X a * X b * X c ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m (X a * X b * X c) = 0
    rw [map_mul,map_mul]
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · subst c
        exact pure a
      · rw [mul_assoc,different a c hac,mul_zero]
    · rw [different a b hab,zero_mul]
  let V := homogeneousSubmodule (Fin 3) k 1
  have all3 : V ^ 3 ≤ J.restrictScalars k := by
    have cube : V ^ 3 = (V * V) * V :=
      (pow_succ V 2).trans (congrArg (fun U : Submodule k S => U * V) (pow_two V))
    have vars : V = Submodule.span k (Set.range (X : Fin 3 → S)) :=
      homogeneousSubmodule_one_eq_span_X (σ := Fin 3) (R := k)
    rw [cube,vars,Submodule.span_mul_span,Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩,_,⟨c,rfl⟩,rfl⟩
    exact all a b c
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← homogeneousSubmodule_one_pow, pow_add]
  apply Submodule.mul_le.mpr
  intro a ha b _
  exact J.mul_mem_right b (all3 ha)

end FanoThreefolds.PanelB.ArtinianModel
end

section
open MvPolynomial Module
universe u
namespace FanoThreefolds.PanelB.ArtinianModel
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => MvPolynomial (Fin 7) k
local notation "A" => homogeneousSubmodule (Fin 7) k
local notation "B" => homogeneousSubmodule (Fin 3) k

variable (k) in
/-- Five explicit classes span the *entire* ternary model. -/
theorem ternary_quotient_dimension_bound :
    Module.Finite k (MvPolynomial (Fin 3) k ⧸ ternaryIdeal k) ∧
      Module.finrank k (MvPolynomial (Fin 3) k ⧸ ternaryIdeal k) ≤ 5 := by
  classical
  let J := ternaryIdeal k
  let π := Ideal.Quotient.mk J
  let e := fun i : Fin 3 => π (X i)
  let t := e 0*e 0
  let v : Fin 5 → R ⧸ J := ![1,e 0,e 1,e 2,t]
  let W := Submodule.span k (Set.range v)
  have basic (i : Fin 5) : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  have lin (i : Fin 3) : e i ∈ W := by
    fin_cases i
    · exact basic 1
    · exact basic 2
    · exact basic 3
  have g (i : Fin 5) : π (quadraticGenerators (X 0) (X 1) (X 2) i)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_range_self
      (f := quadraticGenerators (X 0 : R) (X 1) (X 2)) (x := i))
  have xy : e 0*e 1=0 := (π.map_mul _ _).symm.trans (g 0)
  have xz : e 0*e 2=0 := (π.map_mul _ _).symm.trans (g 1)
  have yz : e 1*e 2=0 := (π.map_mul _ _).symm.trans (g 2)
  have sameSquare (a : Fin 3) (h : π ((X 0 : R)^2 - (X a)^2) = 0) :
      e a * e a = t := by
    rw [map_sub,map_pow,map_pow] at h
    change π (X a) * π (X a) = π (X 0) * π (X 0)
    simpa only [pow_two] using (sub_eq_zero.mp h).symm
  have yy : e 1*e 1=t := sameSquare 1 (g 3)
  have zz : e 2*e 2=t := sameSquare 2 (g 4)
  have quadratic (i j : Fin 3) : e i*e j ∈ W := by
    have diag : t ∈ W := basic 4
    have zero_mem_of {b : R ⧸ J} (h : b = 0) : b ∈ W := h.symm ▸ W.zero_mem
    fin_cases i <;> fin_cases j
    · exact diag
    · exact zero_mem_of xy
    · exact zero_mem_of xz
    · exact zero_mem_of ((mul_comm _ _).trans xy)
    · exact yy.symm ▸ diag
    · exact zero_mem_of yz
    · exact zero_mem_of ((mul_comm _ _).trans xz)
    · exact zero_mem_of ((mul_comm _ _).trans yz)
    · exact zz.symm ▸ diag
  have cubic (i : Fin 3) : t*e i=0 := by
    have mem : (X 0 * X 0 * X i : R) ∈ homogeneousSubmodule (Fin 3) k 3 :=
      ((isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k (0 : Fin 3))).mul (isHomogeneous_X k i)
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneous_ge_three_le_ternaryIdeal 3 (by decide) mem)
    simpa only [map_mul] using h
  have stable (j : Fin 3) (p : R ⧸ J) (hp : p ∈ W) : p*e j ∈ W := by
    let m := LinearMap.mul k (R ⧸ J) (e j)
    have closure : W ≤ W.comap m := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change e j*v i ∈ W
      rw [mul_comm]
      fin_cases i
      · change 1 * e j ∈ W; simpa using lin j
      · exact quadratic 0 j
      · exact quadratic 1 j
      · exact quadratic 2 j
      · change t*e j ∈ W; rw [cubic]; exact W.zero_mem
    rw [mul_comm]
    exact closure hp
  have polynomial (p : R) : π p ∈ W := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have scalar : π (MvPolynomial.C a) = a • (1 : R ⧸ J) := by
        change algebraMap k (R ⧸ J) a = a • (1 : R ⧸ J)
        rw [Algebra.algebraMap_eq_smul_one]
      rw [scalar]
      exact W.smul_mem a (show (1 : R ⧸ J) ∈ W from basic 0)
    | add p q hp hq =>
      rw [map_add]
      exact W.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      exact stable j (π p) hp
  have span : W=⊤ := by
    apply top_unique
    intro w _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I:=J) w
    exact polynomial p
  let φ := Fintype.linearCombination k v
  have onto : Function.Surjective φ := LinearMap.range_eq_top.mp ((Fintype.range_linearCombination k v).trans span)
  refine ⟨Module.Finite.of_surjective φ onto,?_⟩
  simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.smul_one_eq_cast] using LinearMap.finrank_le_finrank_of_surjective (f:=φ) onto

/-- The five-quadric ternary ideal is the entire kernel of any surjective
map with this multiplication table and five-dimensional target. -/
theorem ternary_kernel {E : Type*} [CommRing E] [Algebra k E] [Module.Finite k E]
    (φ : R →ₐ[k] E) (onto : Function.Surjective φ) (dim : Module.finrank k E=5)
    (law : ∀ i j : Fin 3, φ (X i)*φ (X j) = if i=j then φ (X 0)*φ (X 0) else 0) :
    RingHom.ker φ.toRingHom = ternaryIdeal k := by
  classical
  let J := ternaryIdeal k
  have le : J ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (quadraticGenerators (X 0) (X 1) (X 2) i)=0
    have off (a b : Fin 3) (h : a≠b) : φ (X a)*φ (X b)=0 := (law a b).trans (if_neg h)
    have diag (a : Fin 3) : φ (X a)^2=φ (X 0)^2 := by
      rw [pow_two,pow_two]
      exact (law a a).trans (if_pos (rfl : a = a))
    fin_cases i
    · exact (φ.map_mul _ _).trans (off 0 1 (by decide))
    · exact (φ.map_mul _ _).trans (off 0 2 (by decide))
    · exact (φ.map_mul _ _).trans (off 1 2 (by decide))
    · change φ (X 0^2-X 1^2)=0
      rw [map_sub,map_pow,map_pow,diag 1,sub_self]
    · change φ (X 0^2-X 2^2)=0
      rw [map_sub,map_pow,map_pow,diag 2,sub_self]
  let F := Ideal.Quotient.liftₐ J φ fun r hr => RingHom.mem_ker.mp (le hr)
  have sur : Function.Surjective F := fun e => by obtain ⟨q,rfl⟩ := onto e; exact ⟨Ideal.Quotient.mk J q,rfl⟩
  obtain ⟨fin,upper⟩ := ternary_quotient_dimension_bound k
  letI : Module.Finite k (R ⧸ J) := fin
  have lower := LinearMap.finrank_le_finrank_of_surjective (f:=F.toLinearMap) sur
  have eq : Module.finrank k (R ⧸ J)=Module.finrank k E := le_antisymm (upper.trans_eq dim.symm) lower
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq (f:=F.toLinearMap)).2 sur
  refine le_antisymm (fun q h => Ideal.Quotient.eq_zero_iff_mem.mp (inj ?_)) le
  exact (show F (Ideal.Quotient.mk J q)=0 from RingHom.mem_ker.mp h).trans (map_zero F).symm

/-- In the selected coordinates the ideal of the actual four-parameter
Artinian reduction is precisely the ternary model, including all degrees. -/
theorem image_parameter_ideal (V : Ideal S) [Module.Finite k (S ⧸ V)] (dim : Module.finrank k (S ⧸ V)=5)
    (a : Fin 3 → A 1) (b : Fin 7 → B 1) (sends : ∀ i,LinearSection.substitution b (a i).val=X i)
    (kills : RingHom.ker (LinearSection.substitution b).toRingHom ≤ V)
    (law : ∀ i j, let m := Ideal.Quotient.mk V
      m (a i).val*m (a j).val = if i=j then m (a 0).val*m (a 0).val else 0) :
    Ideal.map (LinearSection.substitution b).toRingHom V = ternaryIdeal k := by
  let f := (LinearSection.substitution b).toRingHom
  let g : R →ₐ[k] S := MvPolynomial.aeval (fun i : Fin 3 => (a i).val)
  let m := Ideal.Quotient.mk V
  let φ := (Ideal.Quotient.mkₐ k V).comp g
  have split : f.comp g.toRingHom = RingHom.id R := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f,g]
    · intro i
      change f (g (X i))=X i
      rw [show g (X i)=(a i).val from MvPolynomial.aeval_X _ _]
      exact sends i
  have comm (p : S) : φ (f p)=m p := by
    apply sub_eq_zero.mp
    change m (g (f p))-m p=0
    rw [←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    apply kills
    apply RingHom.mem_ker.mpr
    rw [map_sub,show f (g (f p))=f p from RingHom.congr_fun split (f p),sub_self]
  have onto : Function.Surjective φ := by
    intro v
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective (I:=V) v
    exact ⟨f q,comm q⟩
  have variableImage (i : Fin 3) : φ (X i) = m (a i).val := by
    change m (g (X i)) = m (a i).val
    exact congrArg m (MvPolynomial.aeval_X (fun n : Fin 3 => (a n).val) i)
  have ker := ternary_kernel φ onto dim fun i j => by
    simp only [variableImage]
    exact law i j
  rw [←ker]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    exact RingHom.mem_ker.mpr ((comm p).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp))
  · intro q hq
    have pre : g q ∈ V := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hq)
    have back : f (g q) = q := RingHom.congr_fun split q
    change q ∈ Ideal.map f V
    rw [← back]
    exact Ideal.mem_map_of_mem f pre

end FanoThreefolds.PanelB.ArtinianModel
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
universe u
namespace FanoThreefolds.PanelB
attribute [local instance] MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance ternarySpecializationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- A genuine graded polynomial specialization of the original seven-variable
coordinate ideal to the five explicit ternary quadrics. Its kernel in the
ambient polynomial ring is generated by four independent linear forms, and
their successive classes on the variety are regular. -/
theorem degreeFive_ternary_specialization {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X=3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (d : selfIntersectionNumber k s (𝟙 X) 3 hd.le H=5)
    (primitive : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH)))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6 = s) (e : degreeFiveTwist j 1 ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) :
    let A := polyGrading k 6
    let I := idealOfClosedSubscheme A j
    ∃ (x₀ x₁ x₂ x₃ : A 1) (y : Fin 3 → A 1) (b : Fin 7 → polyGrading k 2 1),
      let x : Fin 4 → A 1 := ![x₀,x₁,x₂,x₃]
      let f := (LinearSection.substitution b).toRingHom
      let J := I ⊔ Ideal.span {x₀.val}
      let K := J ⊔ Ideal.span {x₁.val}
      let U := K ⊔ Ideal.span {x₂.val}
      IsRegular (Ideal.Quotient.mk I x₀.val) ∧ IsRegular (Ideal.Quotient.mk J x₁.val) ∧
      IsRegular (Ideal.Quotient.mk K x₂.val) ∧ IsRegular (Ideal.Quotient.mk U x₃.val) ∧
      LinearIndependent k x ∧ Function.Surjective f ∧ (∀ i,f (y i).val=MvPolynomial.X i) ∧
      RingHom.ker f = Ideal.span (Set.range fun i => (x i).val) ∧
      Ideal.map f I = ArtinianModel.ternaryIdeal k := by
  classical
  intro A I
  obtain ⟨x₀,x₁,x₂,x₃,r₀,r₁,r₂,r₃,_,y,table,nz,ind⟩ :=
    degreeFive_framed_regular_parameters s hd H hH ample sq d primitive j structureTriangle e linear
  let x : Fin 4 → A 1 := ![x₀,x₁,x₂,x₃]
  let J := I ⊔ Ideal.span {x₀.val}
  let K := J ⊔ Ideal.span {x₁.val}
  let U := K ⊔ Ideal.span {x₂.val}
  let V := U ⊔ Ideal.span {x₃.val}
  let S := MvPolynomial (Fin 7) k
  letI : Nontrivial (S ⧸ V) := ⟨⟨_,_,nz⟩⟩
  have li : LinearIndependent k x := regularFour_independent I x₀ x₁ x₂ x₃ inferInstance r₀ r₁ r₂ r₃
  have hom : I.IsHomogeneous A := idealOfClosedSubscheme_isHomogeneous _ j
  have ht := degreeFive_quotientPiece_hilbert I hom
    (degreeFive_coordinate_hilbert s hd H hH ample sq d primitive.2 j structureTriangle e linear)
    x₀ x₁ x₂ x₃ r₀ r₁ r₂ r₃
  have hV : V.IsHomogeneous A := homogeneous_adjoin_linear (homogeneous_adjoin_linear
    (homogeneous_adjoin_linear (homogeneous_adjoin_linear hom x₀) x₁) x₂) x₃
  obtain ⟨finite,_,rank⟩ := quintic_hilbert_isArtinian V hV ht
  letI : Module.Finite k (S ⧸ V) := finite
  have zero (i : Fin 4) : (x i).val ∈ V := by
    have jK : J ≤ K := le_sup_left
    have kU : K ≤ U := le_sup_left
    have uV : U ≤ V := le_sup_left
    have m₀ : Ideal.span {x₀.val} ≤ J := le_sup_right
    have m₁ : Ideal.span {x₁.val} ≤ K := le_sup_right
    have m₂ : Ideal.span {x₂.val} ≤ U := le_sup_right
    have m₃ : Ideal.span {x₃.val} ≤ V := le_sup_right
    fin_cases i
    · exact uV (kU (jK (m₀ (Ideal.mem_span_singleton_self _))))
    · exact uV (kU (m₁ (Ideal.mem_span_singleton_self _)))
    · exact uV (m₂ (Ideal.mem_span_singleton_self _))
    · exact m₃ (Ideal.mem_span_singleton_self _)
  obtain ⟨b,vars,onto,kern⟩ := ternary_substitution_of_parameters V x y li zero (ht 1) ind
  let f := (LinearSection.substitution b).toRingHom
  have kills : RingHom.ker f ≤ V := by rw [kern]; exact Ideal.span_le.mpr (Set.range_subset_iff.mpr zero)
  have full := ArtinianModel.image_parameter_ideal V rank y b vars kills table
  have vanish (i : Fin 4) : f (x i).val=0 := by
    apply RingHom.mem_ker.mp
    change (x i).val ∈ RingHom.ker (LinearSection.substitution b).toRingHom
    rw [kern]
    exact Ideal.mem_span_range_self (f := fun h => (x h).val) (x := i)
  have v₀ : f x₀.val=0 := vanish 0
  have v₁ : f x₁.val=0 := vanish 1
  have v₂ : f x₂.val=0 := vanish 2
  have v₃ : f x₃.val=0 := vanish 3
  have simplifyIdeal : Ideal.map f V = Ideal.map f I := by
    change Ideal.map f ((((I ⊔ Ideal.span {x₀.val}) ⊔ Ideal.span {x₁.val}) ⊔ Ideal.span {x₂.val}) ⊔
      Ideal.span {x₃.val}) = _
    simp only [Ideal.map_sup,Ideal.map_span,Set.image_singleton,v₀,v₁,v₂,v₃,Ideal.span_singleton_zero,sup_bot_eq]
  exact ⟨x₀,x₁,x₂,x₃,y,b,r₀,r₁,r₂,r₃,li,onto,vars,kern,simplifyIdeal.symm.trans full⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open scoped HomogeneousIdeal Pointwise
universe u
namespace FanoThreefolds.PanelB
attribute [local instance] MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance quinticQuadraticIdealTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "R" => MvPolynomial (Fin 3) k
local notation "A" => homogeneousSubmodule (Fin 7) k
local notation "B" => homogeneousSubmodule (Fin 3) k

theorem ideal_of_fourList_eq_span {U : Type*} [CommRing U] (a b c d : U) :
    Ideal.ofList [a,b,c,d] = Ideal.span (Set.range (![a,b,c,d] : Fin 4 → U)) := by
  apply congrArg Ideal.span
  ext x
  change x ∈ [a,b,c,d] ↔ ∃ i : Fin 4, (![a,b,c,d] : Fin 4 → U) i=x
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp

theorem lift_ternary_quadratic_ideal (I : Ideal S) (homI : I.IsHomogeneous A) (x₀ x₁ x₂ x₃ : A 1)
    (r₀ : IsRegular (Ideal.Quotient.mk I x₀.val))
    (r₁ : IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.span {x₀.val}) x₁.val))
    (r₂ : IsRegular (Ideal.Quotient.mk ((I ⊔ Ideal.span {x₀.val}) ⊔ Ideal.span {x₁.val}) x₂.val))
    (r₃ : IsRegular (Ideal.Quotient.mk (((I ⊔ Ideal.span {x₀.val}) ⊔ Ideal.span {x₁.val}) ⊔ Ideal.span {x₂.val}) x₃.val))
    (b : Fin 7 → B 1) (onto : Function.Surjective (LinearSection.substitution b))
    (kern : RingHom.ker (LinearSection.substitution b).toRingHom =
      Ideal.span (Set.range fun i => ((![x₀,x₁,x₂,x₃] : Fin 4 → A 1) i).val))
    (img : Ideal.map (LinearSection.substitution b).toRingHom I = ArtinianModel.ternaryIdeal k) :
    ∃ q : Fin 5 → A 2, I=Ideal.span (Set.range fun i => (q i).val) ∧
      ∀ i,(LinearSection.substitution b) (q i).val =
        ArtinianModel.quadraticGenerators (X 0:R) (X 1) (X 2) i := by
  classical
  let φ := LinearSection.substitution b
  let f := φ.toRingHom
  let P := RingHom.ker f
  let x : Fin 4 → A 1 := ![x₀,x₁,x₂,x₃]
  let rs := [x₀.val,x₁.val,x₂.val,x₃.val]
  have eqP : Ideal.ofList rs=P := by
    change Ideal.ofList [x₀.val,x₁.val,x₂.val,x₃.val] = RingHom.ker (LinearSection.substitution b).toRingHom
    rw [ideal_of_fourList_eq_span,kern]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    fin_cases i <;> rfl
  have weak := regularFour_to_weaklyRegular I x₀.val x₁.val x₂.val x₃.val r₀ r₁ r₂ r₃
  have meet : I ⊓ P=P • I := by
    simpa only [eqP,Ideal.smul_eq_mul,Ideal.mul_top] using regularList_submodule_intersection I rs weak
  have irrelevant : P ≤ (HomogeneousIdeal.irrelevant A).toIdeal := by
    rw [show P=Ideal.span (Set.range fun i => (x i).val) from kern]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact HomogeneousIdeal.mem_irrelevant_of_mem A (by decide : 0<1) (x i).property
  let v : Fin 5 → R := ArtinianModel.quadraticGenerators (X 0) (X 1) (X 2)
  have mul₂ (i j : Fin 3) : (X i*X j:R)∈B 2 :=
    (isHomogeneous_X k i).mul (isHomogeneous_X k j)
  have home (i : Fin 5) : v i ∈ B 2 := by
    fin_cases i
    · exact mul₂ 0 1
    · exact mul₂ 0 2
    · exact mul₂ 1 2
    · change (X 0 : R)^2 - (X 1)^2 ∈ B 2
      rw [pow_two,pow_two]
      exact (B 2).sub_mem (mul₂ 0 0) (mul₂ 1 1)
    · change (X 0 : R)^2 - (X 2)^2 ∈ B 2
      rw [pow_two,pow_two]
      exact (B 2).sub_mem (mul₂ 0 0) (mul₂ 2 2)
  have lift (i : Fin 5) : ∃ q : A 2, q.val ∈ I ∧ f q.val=v i := by
    have vi : v i ∈ Ideal.map f I := by
      change v i ∈ Ideal.map (LinearSection.substitution b).toRingHom I
      rw [img]
      exact Ideal.mem_span_range_self (f := v) (x := i)
    obtain ⟨p,hp,h⟩ := (Ideal.mem_map_iff_of_surjective f onto).1 vi
    refine ⟨DirectSum.decompose A p 2,(homI.mem_iff A).1 hp 2,?_⟩
    have eq := DirectSum.coe_decompose_map (ℳ:=A) (𝒩:=B) f.toAddMonoidHom
      (fun _ _ h => φ.map_mem h) 2 p
    exact eq.symm.trans ((congrArg (fun z : R => (DirectSum.decompose B z 2).val) h).trans
      (DirectSum.decompose_of_mem_same B (home i)))
  choose q inI spec using lift
  let Q := Ideal.span (Set.range fun i => (q i).val)
  have hQ : Q ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr inI)
  have homQ : Q.IsHomogeneous A := Ideal.homogeneous_span A _ (by
    rintro _ ⟨i,rfl⟩; exact ⟨2,(q i).property⟩)
  have hmap : Ideal.map f Q=Ideal.map f I := by
    change Ideal.map f (Ideal.span (Set.range fun i => (q i).val)) = _
    rw [Ideal.map_span,←Set.range_comp,img]
    exact congrArg Ideal.span (congrArg Set.range (funext spec))
  have generated : I ≤ Q ⊔ P • I := by
    intro a ha
    have hm : f a ∈ Ideal.map f Q := hmap.symm ▸ Ideal.mem_map_of_mem f ha
    obtain ⟨b,hb,eq⟩ := (Ideal.mem_map_iff_of_surjective f onto).1 hm
    have diff : a-b ∈ I ⊓ P := ⟨I.sub_mem ha (hQ hb),RingHom.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
    exact Submodule.mem_sup.mpr ⟨b,hb,a-b,meet ▸ diff,by abel⟩
  exact ⟨q,le_antisymm (Submodule.IsHomogeneous.le_of_le_smul_of_le_irrelevant
    (𝒜:=A) homQ homI (IsNoetherian.noetherian I) irrelevant generated) hQ,spec⟩

/-- The *entire* homogeneous ideal of the intrinsic complete embedding is
generated by five independent quadratic equations, all over the original
field. These are actual equations of the supplied closed immersion. -/
theorem degreeFive_coordinate_ideal_five_quadrics [IsAlgClosed k] [CharZero k]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim Y=3) (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (hH : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple Y H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (d : selfIntersectionNumber k s (𝟙 Y) 3 hd.le H=5)
    (primitive : Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H hH)))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6=s) (e : degreeFiveTwist j 1 ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) :
    ∃ q : Fin 5 → A 2, idealOfClosedSubscheme (polyGrading k 6) j = Ideal.span (Set.range fun i => (q i).val) ∧
      LinearIndependent k (fun i => (q i).val) := by
  obtain ⟨x₀,x₁,x₂,x₃,y,b,r₀,r₁,r₂,r₃,_,onto,_,kern,img⟩ :=
    degreeFive_ternary_specialization s hd H hH ample sq d primitive j structureTriangle e linear
  obtain ⟨q,ideal,spec⟩ := lift_ternary_quadratic_ideal _ (idealOfClosedSubscheme_isHomogeneous _ _)
    x₀ x₁ x₂ x₃ r₀ r₁ r₂ r₃ b onto kern img
  let sub : S →ₐ[k] R := MvPolynomial.aeval (fun i : Fin 7 => (b i).val)
  let f : S →ₗ[k] R := sub.toLinearMap
  refine ⟨q,ideal,LinearIndependent.of_comp f ?_⟩
  let v := ArtinianModel.quadraticGenerators (X 0:R) (X 1) (X 2)
  have eq : (f ∘ (fun i => (q i).val)) = v := funext spec
  rw [eq]
  exact (ArtinianModel.exact_ternary_complex (k:=k)).2.2.2

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open scoped Pointwise
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance firstSyzygyLiftMonoidal (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "R" => MvPolynomial (Fin 3) k
local notation "A" => homogeneousSubmodule (Fin 7) k
local notation "B" => homogeneousSubmodule (Fin 3) k

/-- Every homogeneous relation among the specializations of the chosen
quadratic generators lifts in the same coefficient degree. The correction in
the parameter ideal is justified by reduction exactness on the quotient. -/
theorem lift_first_relation_of_regular_parameters (I : Ideal S) (rs : List S)
    (weak : RingTheory.Sequence.IsWeaklyRegular (S ⧸ I) rs)
    (b : Fin 7 → B 1) (onto : Function.Surjective (LinearSection.substitution b))
    (kernel : RingHom.ker (LinearSection.substitution b).toRingHom = Ideal.ofList rs)
    (q : Fin 5 → A 2) (gens : I=Ideal.span (Set.range fun i => (q i).val))
    (n : ℕ) (v : Fin 5 → B n)
    (zero : ∑ i, (v i).val * LinearSection.substitution b (q i).val=0) :
    ∃ w : Fin 5 → A n, (∀ i, LinearSection.substitution b (w i).val = (v i).val) ∧
      ∑ i, (w i).val*(q i).val=0 := by
  classical
  let φ := LinearSection.substitution b
  let f := φ.toRingHom
  let P := Ideal.ofList rs
  let Q := Fintype.linearCombination S (fun i => (q i).val)
  have range : LinearMap.range Q=I := (Fintype.range_linearCombination S _).trans gens.symm
  have meet : I ⊓ P=P • I := by
    simpa only [P,Ideal.smul_eq_mul,Ideal.mul_top] using regularList_submodule_intersection I rs weak
  choose a ha using (fun i => onto (v i).val)
  have fa (i : Fin 5) : f (a i) = (v i).val := ha i
  have van : f (Q a)=0 := by
    change f (∑ i, a i • (q i).val)=0
    rw [map_sum]
    simp only [smul_eq_mul,map_mul,fa]
    exact zero
  have kernelEq : RingHom.ker f = P := kernel
  have inP : Q a ∈ P := by
    rw [← kernelEq]
    exact RingHom.mem_ker.mpr van
  have err : Q a ∈ I ⊓ P := ⟨range ▸ (show Q a ∈ LinearMap.range Q from ⟨a,rfl⟩),inP⟩
  have mapeq : (P • (⊤ : Submodule S (Fin 5 → S))).map Q = P • I := by
    rw [Submodule.map_smul'',Submodule.map_top,range]
  obtain ⟨c,pc,eq⟩ := (show Q a ∈ (P • (⊤ : Submodule S (Fin 5 → S))).map Q from
    mapeq.symm ▸ (meet ▸ err))
  have killed (i : Fin 5) : f (c i)=0 := by
    let ev : (Fin 5 → S) →ₗ[S] S := LinearMap.proj i
    have h : ev c ∈ (P • ⊤ : Ideal S) := Submodule.smul_top_le_comap_smul_top P ev pc
    have m : ev c ∈ P := by simpa only [Ideal.smul_eq_mul,Ideal.mul_top] using h
    apply RingHom.mem_ker.mp
    change c i ∈ RingHom.ker f
    rw [kernelEq]
    exact m
  let z := a-c
  have exactZ : ∑ i,z i*(q i).val=0 := by
    change Q (a-c)=0
    rw [map_sub,eq,sub_self]
  have values (i : Fin 5) : f (z i)=(v i).val := by
    change f (a i-c i)=(v i).val
    rw [map_sub,killed,sub_zero]
    exact fa i
  let w := fun i => DirectSum.decompose A (z i) n
  refine ⟨w,fun i => ?_,?_⟩
  · have h := DirectSum.coe_decompose_map (ℳ:=A) (𝒩:=B) f.toAddMonoidHom
      (fun _ _ h => φ.map_mem h) n (z i)
    exact h.symm.trans ((congrArg (fun p : R => (DirectSum.decompose B p n).val) (values i)).trans
      (DirectSum.decompose_of_mem_same B (v i).property))
  · let pr := GradedRing.proj A (n+2)
    have h := congrArg pr exactZ
    rw [map_sum,map_zero] at h
    have comp (i : Fin 5) : pr (z i*(q i).val)=(w i).val*(q i).val :=
      DirectSum.coe_decompose_mul_add_of_right_mem A (q i).property
    exact (Finset.sum_congr rfl fun i _ => (comp i).symm).trans h

private noncomputable abbrev ternarySyzygyMatrix (k : Type u) [Field k] : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 3) k) :=
  Plucker.entries (ArtinianModel.ternaryEntries (X 0) (X 1) (X 2))

private theorem ternary_column_degree (i j : Fin 5) : (ternarySyzygyMatrix k) i j ∈ B 1 := by
  let v := ArtinianModel.ternaryEntries (X 0 : R) (X 1) (X 2)
  have hX (a : Fin 3) : (X a : R) ∈ B 1 := isHomogeneous_X k a
  have terms (a : Fin 10) : v a ∈ B 1 := by
    fin_cases a
    · exact (B 1).neg_mem (hX 0)
    · exact hX 1
    · exact hX 2
    · exact (B 1).zero_mem
    · exact (B 1).neg_mem (hX 2)
    · exact (B 1).zero_mem
    · exact (B 1).neg_mem (hX 1)
    · exact (B 1).neg_mem (hX 0)
    · exact hX 0
    · exact (B 1).zero_mem
  change Plucker.entries v i j ∈ B 1
  fin_cases i <;> fin_cases j
  · exact (B 1).zero_mem
  · exact terms 0
  · exact terms 1
  · exact terms 2
  · exact terms 3
  · exact (B 1).neg_mem (terms 0)
  · exact (B 1).zero_mem
  · exact terms 4
  · exact terms 5
  · exact terms 6
  · exact (B 1).neg_mem (terms 1)
  · exact (B 1).neg_mem (terms 4)
  · exact (B 1).zero_mem
  · exact terms 7
  · exact terms 8
  · exact (B 1).neg_mem (terms 2)
  · exact (B 1).neg_mem (terms 5)
  · exact (B 1).neg_mem (terms 7)
  · exact (B 1).zero_mem
  · exact terms 9
  · exact (B 1).neg_mem (terms 3)
  · exact (B 1).neg_mem (terms 6)
  · exact (B 1).neg_mem (terms 8)
  · exact (B 1).neg_mem (terms 9)
  · exact (B 1).zero_mem

private theorem ternary_linear_column_independent :
    LinearIndependent k (fun j : Fin 5 => (ternarySyzygyMatrix k).col j) := by
  classical
  let M := ternarySyzygyMatrix k
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let w : Fin 5 → R := fun j => C (c j)
  have van : M.mulVec w=0 := by
    funext l
    have h := congrFun hc l
    change ∑ j, M l j*w j=0
    calc
      _ = ∑ j,c j • M l j := by
        apply Finset.sum_congr rfl
        intro j _
        exact (mul_comm (M l j) (w j)).trans (MvPolynomial.C_mul' (a := c j) (p := M l j))
      _ = 0 := by simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Matrix.col_apply] using h
  obtain ⟨t,h⟩ := ArtinianModel.kernel_ternaryEntries w van
  have coeff := congrArg (MvPolynomial.constantCoeff : R →+* k) (h i)
  fin_cases i <;> simpa [w,ArtinianModel.quadraticGenerators] using coeff

/-- For the original supplied embedded variety, the five linear columns of
the explicit ternary alternating matrix lift to five linearly independent
degree-three relations of the actual homogeneous generators. The displayed
map is the same four-parameter specialization as for the generators. -/
theorem degreeFive_original_linear_syzygy_lift [IsAlgClosed k] [CharZero k]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim Y=3) (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (hH : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple Y H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (d : selfIntersectionNumber k s (𝟙 Y) 3 hd.le H=5)
    (primitive : Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H hH)))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6=s) (e : degreeFiveTwist j 1 ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) :
    let I := idealOfClosedSubscheme (polyGrading k 6) j
    ∃ (q : Fin 5 → A 2) (D : Matrix (Fin 5) (Fin 5) (A 1)) (b : Fin 7 → B 1),
      I=Ideal.span (Set.range fun i => (q i).val) ∧
      (∀ i, LinearSection.substitution b (q i).val =
        ArtinianModel.quadraticGenerators (MvPolynomial.X 0:R) (MvPolynomial.X 1) (MvPolynomial.X 2) i) ∧
      (∀ i l, LinearSection.substitution b (D i l).val =
        Plucker.entries (ArtinianModel.ternaryEntries (MvPolynomial.X 0:R) (MvPolynomial.X 1) (MvPolynomial.X 2)) i l) ∧
      (∀ l, ∑ i, (D i l).val*(q i).val=0) ∧
      LinearIndependent k (fun l i => (D i l).val) := by
  classical
  intro I
  obtain ⟨x₀,x₁,x₂,x₃,_,b,r₀,r₁,r₂,r₃,_,onto,_,ker,img⟩ :=
    degreeFive_ternary_specialization s hd H hH ample sq d primitive j structureTriangle e linear
  obtain ⟨q,gen,qspec⟩ := lift_ternary_quadratic_ideal I (idealOfClosedSubscheme_isHomogeneous _ _)
    x₀ x₁ x₂ x₃ r₀ r₁ r₂ r₃ b onto ker img
  let rs := [x₀.val,x₁.val,x₂.val,x₃.val]
  have kernel : RingHom.ker (LinearSection.substitution b).toRingHom = Ideal.ofList rs := by
    rw [ker,ideal_of_fourList_eq_span]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    fin_cases i <;> rfl
  have weak := regularFour_to_weaklyRegular I x₀.val x₁.val x₂.val x₃.val r₀ r₁ r₂ r₃
  let M := ternarySyzygyMatrix k
  let Q := ArtinianModel.quadraticGenerators (X 0:R) (X 1) (X 2)
  have ex : Function.Exact M.mulVecLin (Fintype.linearCombination R Q) :=
    (ArtinianModel.exact_ternary_complex (k:=k)).2.2.1
  let col : Fin 5 → Fin 5 → B 1 := fun l i => ⟨M i l,ternary_column_degree i l⟩
  have relation (l : Fin 5) : ∑ i, (col l i).val * LinearSection.substitution b (q i).val=0 := by
    have z := (ex (M.col l)).2 ⟨Pi.single l 1,M.mulVec_single_one l⟩
    change ∑ i, M.col l i • Q i = 0 at z
    simpa only [col,Matrix.col_apply,smul_eq_mul,qspec] using z
  choose w val zero using fun l =>
    lift_first_relation_of_regular_parameters I rs weak b onto kernel q gen 1 (col l) (relation l)
  let D : Matrix (Fin 5) (Fin 5) (A 1) := fun i l => w l i
  refine ⟨q,D,b,gen,qspec,fun i l => val l i,zero,?_⟩
  let sub : S →ₐ[k] R := MvPolynomial.aeval (fun i : Fin 7 => (b i).val)
  let ev : S →ₗ[k] R := sub.toLinearMap
  let F : (Fin 5 → S) →ₗ[k] (Fin 5 → R) := LinearMap.pi fun i => ev.comp (LinearMap.proj i)
  apply LinearIndependent.of_comp F
  have eq : F ∘ (fun l i => (D i l).val) = fun l => M.col l := funext fun l => funext fun i => val l i
  rw [eq]
  exact ternary_linear_column_independent

end FanoThreefolds.PanelB
end
end

section
section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance restartRecognitionTensor (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

private theorem ternaryMatrix_linearEntries (k : Type u) [Field k] (i l : Fin 5) :
    (Plucker.entries (ArtinianModel.ternaryEntries
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) (MvPolynomial.X 1) (MvPolynomial.X 2))) i l ∈
      homogeneousSubmodule (Fin 3) k 1 := by
  let V := homogeneousSubmodule (Fin 3) k 1
  let x (a : Fin 3) : V := ⟨MvPolynomial.X a, isHomogeneous_X k a⟩
  let p : Fin 10 → V := ![-x 0,x 1,x 2,0,-x 2,0,-x 1,-x 0,x 0,0]
  let m : Matrix (Fin 5) (Fin 5) V :=
    ![![0,p 0,p 1,p 2,p 3],![-p 0,0,p 4,p 5,p 6],![-p 1,-p 4,0,p 7,p 8],
      ![-p 2,-p 5,-p 7,0,p 9],![-p 3,-p 6,-p 8,-p 9,0]]
  have eqn : (m i l).val = (Plucker.entries (ArtinianModel.ternaryEntries
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) (MvPolynomial.X 1) (MvPolynomial.X 2))) i l := by
    fin_cases i <;> fin_cases l <;> rfl
  exact eqn ▸ (m i l).property

private theorem matrixOnPiBasis {R : Type*} [CommRing R] (D : Matrix (Fin 5) (Fin 5) R) (l i : Fin 5) :
    D.mulVecLin (Pi.basisFun R (Fin 5) l) i = D i l :=
  (congrArg (fun v : Fin 5 → R => D.mulVecLin v i) (Pi.basisFun_apply R (Fin 5) l)).trans
    (congrFun (D.mulVec_single_one l) i)

set_option maxHeartbeats 800000 in
/-- The saturated homogeneous ideal of the original complete embedding is the ideal
of five Pfaffians of a single alternating matrix of linear forms over the ground field. -/
theorem degreeFive_completeEmbedding_pfaffians {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim Y=3) (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (hH : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple Y H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (d : selfIntersectionNumber k s (𝟙 Y) 3 hd.le H=5)
    (primitive : Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H hH)))
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (structureTriangle : j ≫ projToSpecCoeff k 6=s) (e : degreeFiveTwist j 1 ≅ H)
    (linear : Function.Surjective (pullbackSectionTop j (twistingSheaf (polyGrading k 6) 1))) :
    ∃ p : Fin 10 → polyGrading k 6 1, idealOfClosedSubscheme (polyGrading k 6) j =
      Ideal.span (Set.range (Plucker.five fun i => (p i).val)) := by
  classical
  let A := polyGrading k 6
  let B := polyGrading k 2
  let S := MvPolynomial (Fin 7) k
  let R := MvPolynomial (Fin 3) k
  let I := idealOfClosedSubscheme A j
  obtain ⟨x₀,x₁,x₂,x₃,_,b,r₀,r₁,r₂,r₃,ind,onto,_,ker,img⟩ :=
    degreeFive_ternary_specialization s hd H hH ample sq d primitive j structureTriangle e linear
  let x : Fin 4 → A 1 := ![x₀,x₁,x₂,x₃]
  let rs := [x₀.val,x₁.val,x₂.val,x₃.val]
  let f := (LinearSection.substitution b).toRingHom
  have kerList : RingHom.ker f=Ideal.ofList rs := by
    rw [ker,ideal_of_fourList_eq_span]
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    fin_cases i <;> rfl
  have weak := regularFour_to_weaklyRegular I x₀.val x₁.val x₂.val x₃.val r₀ r₁ r₂ r₃
  obtain ⟨q,gen,qspec⟩ := lift_ternary_quadratic_ideal I (idealOfClosedSubscheme_isHomogeneous _ j)
    x₀ x₁ x₂ x₃ r₀ r₁ r₂ r₃ b onto ker img
  let Q₀ := ArtinianModel.quadraticGenerators (MvPolynomial.X 0:R) (MvPolynomial.X 1) (MvPolynomial.X 2)
  let M := Plucker.entries (ArtinianModel.ternaryEntries (MvPolynomial.X 0:R) (MvPolynomial.X 1) (MvPolynomial.X 2))
  have colDegree (i l : Fin 5) : M i l ∈ B 1 := ternaryMatrix_linearEntries k i l
  let col := fun (l i : Fin 5) => (⟨M i l,colDegree i l⟩ : B 1)
  have ex₀ : Function.Exact M.mulVecLin (Fintype.linearCombination R Q₀) :=
    (ArtinianModel.exact_ternary_complex (k:=k)).2.2.1
  have relation (l : Fin 5) : ∑ i,(col l i).val*LinearSection.substitution b (q i).val=0 := by
    have z := (ex₀ (M.col l)).2 ⟨Pi.single l 1,M.mulVec_single_one l⟩
    change ∑ i,M.col l i • Q₀ i=0 at z
    simpa only [col,Matrix.col_apply,smul_eq_mul,qspec] using z
  choose w val zero using fun l =>
    lift_first_relation_of_regular_parameters I rs weak b onto kerList q gen 1 (col l) (relation l)
  let D : Matrix (Fin 5) (Fin 5) S := fun i l => (w l i).val
  have Dspec : D.map f=M := Matrix.ext fun i l => val l i
  have qbar : (fun i => f (q i).val)=Q₀ := funext qspec
  have nz : ∃ i,f (q i).val≠0 := ⟨0,(qspec 0).symm ▸ (show Q₀ 0≠0 from mul_ne_zero (X_ne_zero _) (X_ne_zero _))⟩
  obtain ⟨z,zspec,ex₁,ex₂,inj⟩ := degreeFive_exact_resolution_from_ternary I x ind f
    (fun _ _ h => (LinearSection.substitution b).map_mem h) onto ker kerList weak q D
    (fun i l => (w l i).property) gen zero nz (by rw [Dspec,qbar]; exact ex₀)
    (by rw [Dspec,qbar]; exact (ArtinianModel.exact_ternary_complex (k:=k)).2.1)
  let Q := Fintype.linearCombination S fun i => (q i).val
  let Z := LinearMap.toSpanSingleton S (Fin 5 → S) fun i => (z i).val
  have qbasis (i : Fin 5) : Q (Pi.basisFun S (Fin 5) i)=(q i).val := by
    rw [Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul]
  have independent : LinearIndependent k (fun i => (q i).val) := by
    let ev : S →ₗ[k] R :=
      (MvPolynomial.aeval (R := k) (fun i : Fin 7 => (b i).val) : S →ₐ[k] R).toLinearMap
    apply LinearIndependent.of_comp ev
    change LinearIndependent k (fun i => f (q i).val)
    rw [qbar]
    exact (ArtinianModel.exact_ternary_complex (k:=k)).2.2.2
  have coefficients : (fun i => Q (Pi.basisFun S (Fin 5) i)) = fun i => (q i).val := funext qbasis
  have basis_ind : LinearIndependent k (fun i => Q (Pi.basisFun S (Fin 5) i)) :=
    (congrArg (fun v : Fin 5 → S => LinearIndependent k v) coefficients).mpr independent
  have qual (i : Fin 5) : Q (Pi.basisFun S (Fin 5) i) ∈ A 2 :=
    (congrArg (fun v : S => v ∈ A 2) (qbasis i)).mpr (q i).property
  have dlin (l i : Fin 5) : D.mulVecLin (Pi.basisFun S (Fin 5) l) i ∈ A 1 :=
    (congrArg (fun v : S => v ∈ A 1) (matrixOnPiBasis D l i)).mpr (w l i).property
  have zquad (i : Fin 5) : Z 1 i ∈ A 2 := by
    have eqn : Z 1 = fun i => (z i).val := LinearMap.toSpanSingleton_apply_one _ _ _
    exact (congrArg (fun v : S => v ∈ A 2) (congrFun eqn i)).mpr (z i).property
  obtain ⟨p,ideal⟩ := exists_pfaffian_generators_of_homogeneous_resolution Q D.mulVecLin Z
    ex₁ ex₂ inj basis_ind qual dlin zquad
  have selected := congrArg (fun v : Fin 5 → S => Ideal.span (Set.range v)) coefficients
  exact ⟨p,gen.trans (selected.symm.trans ideal)⟩

/-- Intrinsic recognition of the original polarized threefold as a scheme-theoretic
linear section of Gr(2,5) over the original field. -/
theorem primitiveDegreeFiveRecognitionStatement_proved : PrimitiveDegreeFiveRecognitionStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ hH ample sq degree primitive
  obtain ⟨j,closed,structureTriangle,⟨e⟩,complete⟩ := degreeFiveCompleteEmbeddingStatement_proved
    k X s hd H hH ample sq degree primitive
  letI : IsClosedImmersion j := closed
  obtain ⟨p,generators⟩ := degreeFive_completeEmbedding_pfaffians s hd H hH ample sq degree primitive j structureTriangle e complete.2
  have ker := LinearSection.ker_eq_presentationIdeal_of_pfaffian_generators j p generators
  exact ⟨degreeFiveSectionCount s hd H ample sq degree,⟨6,j,closed,structureTriangle,⟨e⟩⟩,
    LinearSection.hasDegreeFivePresentation_of_smoothPfaffians s hd H j structureTriangle ⟨e⟩ p ker⟩

end FanoThreefolds.PanelB
end
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelB

@[instance_reducible] noncomputable local instance restartGrassmannianTensor (Y : Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

/-- Over the original field the threefold really is isomorphic, with its
supplied polarisation, to a smooth three-dimensional linear section of the
native Grassmannian. -/
theorem primitiveDegreeFive_nativeGrassmannianSection {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X=3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (d : selfIntersectionNumber k s (𝟙 X) 3 hd.le H=5)
    (primitive : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH))) :
    ∃ L : Fin 3 → polyGrading k 9 1, LinearIndependent k L ∧
      let D := nativeSectionIdeal k L
      let g := (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom
      Smooth (D.subschemeι ≫ g) ∧ topologicalKrullDim D.subscheme=3 ∧
      ∃ e : X ≅ D.subscheme, e.hom ≫ D.subschemeι ≫ g=s ∧
        Nonempty ((Scheme.Modules.pullback (e.hom ≫ D.subschemeι)).obj (grassmannianPluckerLine k) ≅ H) := by
  obtain ⟨j,cl,sj,⟨hj⟩,L,ind,eq⟩ :=
    (primitiveDegreeFiveRecognitionStatement_proved k X s hd H hH ample sq d primitive).2.2
  letI : IsClosedImmersion j := cl
  let ι := Plucker.immersion k
  let D := nativeSectionIdeal k L
  let g := (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom
  let i := D.subschemeι ≫ ι
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ Plucker.immersion k))
  have same : i.ker = j.ker :=
    (nativeSection_imageIdeal k D.subschemeι L (Scheme.IdealSheafData.ker_subschemeι D)).trans eq.symm
  let f := IsClosedImmersion.lift i j same.le
  have ef : f ≫ i=j := IsClosedImmersion.lift_fac i j same.le
  letI : IsIso f := IsClosedImmersion.isIso_lift i j same
  let e := asIso f
  have proj : (f ≫ D.subschemeι) ≫ ι = j := (Category.assoc f D.subschemeι ι).trans ef
  have triangle : e.hom ≫ D.subschemeι ≫ g=s := by
    change f ≫ D.subschemeι ≫ (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom=s
    rw [←Plucker.immersion_over k]
    calc
      _ = (f ≫ i) ≫ projToSpecCoeff k 9 := by simp only [i,ι,Category.assoc]
      _ = s := (congrArg (· ≫ projToSpecCoeff k 9) ef).trans sj
  have back : D.subschemeι ≫ g=e.inv ≫ s := by rw [←triangle]; simp only [Iso.inv_hom_id_assoc]
  refine ⟨L,ind,?_,?_,e,triangle,?_⟩
  · rw [back]; infer_instance
  · exact (IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).trans hd
  · let M := twistingSheaf (polyGrading k 9) 1
    exact ⟨(Scheme.Modules.pullback (f ≫ D.subschemeι)).mapIso (Plucker.immersionPolarization k) ≪≫
      (Scheme.Modules.pullbackComp (f ≫ D.subschemeι) ι).app M ≪≫
      (Scheme.Modules.pullbackCongr proj).app M ≪≫ hj⟩

end FanoThreefolds.PanelB
end

