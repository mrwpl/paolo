import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.Quotient.Operations
import StacksFrontier.RingTheory.GradedAlgebra.Nakayama

open Function RingTheory.Sequence
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelB
variable {R : Type u} [CommRing R] {F : Type v} [AddCommGroup F] [Module R F]

/-- Specialization along an entire regular sequence preserves the inclusion
of a submodule when the sequence is regular on its quotient. This is the
intersection identity used both on the equation ideal and on the syzygies. -/
theorem regularList_submodule_intersection (N : Submodule R F) (xs : List R)
    (r : IsWeaklyRegular (F ⧸ N) xs) :
    N ⊓ (Ideal.ofList xs • (⊤ : Submodule R F)) = Ideal.ofList xs • N := by
  let P := Ideal.ofList xs
  let z : N →ₗ[R] N := 0
  have l : Exact z N.subtype := (LinearMap.exact_zero_iff_injective _ _).2 N.injective_subtype
  have ex := map_first_exact_on_four_term_right_exact_of_isSMulRegular_last
    l (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective r
  have inc := (l.exact_mapQ_iff (Submodule.smul_top_le_comap_smul_top P z)
    (Submodule.smul_top_le_comap_smul_top P N.subtype)).mp ex
  rw [Submodule.map_smul'',Submodule.map_top,Submodule.range_subtype] at inc
  exact le_antisymm inc (le_inf Submodule.smul_le_right (smul_mono_right P le_top))

/-- A submodule inherits weak regularity from a free presentation and its
quotient.  This gives the next induction step for the *actual* syzygy. -/
theorem regularList_on_submodule (N : Submodule R F) (xs : List R)
    (rF : IsWeaklyRegular F xs) (rQ : IsWeaklyRegular (F ⧸ N) xs) :
    IsWeaklyRegular N xs := by
  constructor
  intro i hi
  let t := xs[i]
  let P := Ideal.ofList (xs.take i)
  have prefixReg : IsWeaklyRegular (F ⧸ N) (xs.take i) :=
    ((isWeaklyRegular_append_iff (F ⧸ N) (xs.take i) (xs.drop i)).1 (by simpa using rQ)).1
  have meet := regularList_submodule_intersection N (xs.take i) prefixReg
  have a : IsSMulRegular (F ⧸ (P • ⊤ : Submodule R F)) t := rF.regular_mod_prev i hi
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem (P • ⊤ : Submodule R N) t).2
  intro x hx
  have mapEqu : (P • (⊤ : Submodule R N)).map N.subtype = P • N := by
    rw [Submodule.map_smul'',Submodule.map_top,Submodule.range_subtype]
  have mulMem : t • x.val ∈ P • (⊤ : Submodule R F) := by
    apply smul_mono_right P (show N≤⊤ from le_top)
    rw [←mapEqu]
    exact ⟨t • x,hx,rfl⟩
  have mem : x.val ∈ P • (⊤ : Submodule R F) :=
    (isSMulRegular_quotient_iff_mem_of_smul_mem _ t).1 a x.val mulMem
  have xmem : x.val ∈ (P • (⊤ : Submodule R N)).map N.subtype :=
    mapEqu.symm ▸ (meet ▸ (show x.val ∈ N ⊓ (P • ⊤ : Submodule R F) from ⟨x.property,mem⟩))
  obtain ⟨y,hy,eq⟩ := xmem
  exact (Subtype.ext eq) ▸ hy

/-- Weak regularity of a four-element list on the quotient module, written
in terms of the actual successive ring quotients used by the cuts. -/
theorem regularFour_to_weaklyRegular (I : Ideal R) (a b c d : R)
    (ra : IsRegular (Ideal.Quotient.mk I a))
    (rb : IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.span {a}) b))
    (rc : IsRegular (Ideal.Quotient.mk ((I ⊔ Ideal.span {a}) ⊔ Ideal.span {b}) c))
    (rd : IsRegular (Ideal.Quotient.mk (((I ⊔ Ideal.span {a}) ⊔ Ideal.span {b}) ⊔ Ideal.span {c}) d)) :
    IsWeaklyRegular (R ⧸ I) [a,b,c,d] := by
  have step (P : Ideal R) (t : R) (reg : IsRegular (Ideal.Quotient.mk (I ⊔ P) t)) :
      IsSMulRegular ((R ⧸ I) ⧸ (P • ⊤ : Submodule R (R ⧸ I))) t := by
    have eq : (P • (⊤ : Submodule R (R ⧸ I))).comap I.mkQ = I ⊔ P := by
      rw [Submodule.comap_smul_top_of_surjective P I.mkQ I.mkQ_surjective,Submodule.ker_mkQ,
        Ideal.smul_eq_mul,Ideal.mul_top,sup_comm]
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ t).2
    intro z hz
    obtain ⟨y,rfl⟩ := I.mkQ_surjective z
    change I.mkQ y ∈ P • ⊤
    have hty : t*y ∈ I ⊔ P := by
      rw [←eq]
      change I.mkQ (t • y) ∈ (P • (⊤ : Submodule R (R ⧸ I)))
      rw [I.mkQ.map_smul]
      exact hz
    let m := Ideal.Quotient.mk (I ⊔ P)
    have zero : m t*m y = m t*0 := by rw [←map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hty,mul_zero]
    exact (show y ∈ (P • ⊤ : Submodule R (R ⧸ I)).comap I.mkQ from
      eq.symm ▸ Ideal.Quotient.eq_zero_iff_mem.mp (reg.left zero))
  have move {J J' : Ideal R} (h : J = J') (t : R) :
      _root_.IsRegular (Ideal.Quotient.mk J' t) → _root_.IsRegular (Ideal.Quotient.mk J t) := by
    cases h
    exact id
  apply (isWeaklyRegular_iff_Fin _ _).2
  intro i
  fin_cases i <;> apply step
  · change _root_.IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList []) a)
    exact move (J' := I) (by simp only [Ideal.ofList_nil,sup_bot_eq]) a ra
  · change _root_.IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList [a]) b)
    exact move (J' := I ⊔ Ideal.span {a}) (by rw [Ideal.ofList_singleton]) b rb
  · change _root_.IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList [a,b]) c)
    exact move (J' := (I ⊔ Ideal.span {a}) ⊔ Ideal.span {b})
      (by simp only [Ideal.ofList_cons,Ideal.ofList_nil,sup_bot_eq,sup_assoc]) c rc
  · change _root_.IsRegular (Ideal.Quotient.mk (I ⊔ Ideal.ofList [a,b,c]) d)
    exact move (J' := ((I ⊔ Ideal.span {a}) ⊔ Ideal.span {b}) ⊔ Ideal.span {c})
      (by simp only [Ideal.ofList_cons,Ideal.ofList_nil,sup_bot_eq,sup_assoc]) d rd

end FanoThreefolds.PanelB
