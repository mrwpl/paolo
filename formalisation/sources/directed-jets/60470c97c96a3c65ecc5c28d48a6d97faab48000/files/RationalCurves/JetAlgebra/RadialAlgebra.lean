import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Ideal

/-! The affine high-coefficient and radial ideals, with the exact polynomial
quotient on an open where one entry of the section is invertible.
These are the ambient ideals; passage to the actual jet-equation quotient
and gluing on the curve are separate obligations. -/

open MvPolynomial
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R ι : Type*} [CommRing R] {k b : ℕ}

def highIdeal (k b : ℕ) : Ideal (MvPolynomial (Fin k × ι) R) :=
  Ideal.span {p | ∃ q : Fin k, ∃ i : ι, b ≤ q.val ∧ p = X (q,i)}

def radialIdeal (k b : ℕ) (s : ι → R) : Ideal (MvPolynomial (Fin k × ι) R) :=
  Ideal.span {p | ∃ q : Fin k, ∃ i j : ι, q.val < b ∧
    p = C (s i) * X (q,j) - C (s j) * X (q,i)}

def radialEval (k b : ℕ) (s : ι → R) :
    MvPolynomial (Fin k × ι) R →+* MvPolynomial (Fin b) R :=
  eval₂Hom C (fun x => if h : x.1.val < b then C (s x.2) * X ⟨x.1.val,h⟩ else 0)

theorem highIdeal_fg [Finite ι] : (highIdeal (R := R) (ι := ι) k b).FG := by
  apply Submodule.fg_span
  refine (Set.finite_range (fun x : Fin k × ι => (X x : MvPolynomial (Fin k × ι) R))).subset ?_
  rintro p ⟨q,i,_,rfl⟩
  exact ⟨(q,i),rfl⟩

theorem radialIdeal_fg [Finite ι] (s : ι → R) : (radialIdeal k b s).FG := by
  apply Submodule.fg_span
  refine (Set.finite_range (fun x : Fin k × ι × ι =>
    (C (s x.2.1) * X (x.1,x.2.2) - C (s x.2.2) * X (x.1,x.2.1) :
      MvPolynomial (Fin k × ι) R))).subset ?_
  rintro p ⟨q,i,j,_,rfl⟩
  exact ⟨(q,i,j),rfl⟩

theorem high_radial_le_kernel (s : ι → R) :
    highIdeal (R := R) (ι := ι) k b ⊔ radialIdeal k b s ≤ RingHom.ker (radialEval k b s) := by
  apply sup_le
  · refine Ideal.span_le.mpr ?_
    rintro p ⟨q,i,hq,rfl⟩
    simp [RingHom.mem_ker,radialEval,not_lt.mpr hq]
  · refine Ideal.span_le.mpr ?_
    rintro p ⟨q,i,j,hq,rfl⟩
    change radialEval k b s (C (s i) * X (q,j) - C (s j) * X (q,i)) = 0
    simp only [radialEval,map_sub,map_mul,eval₂Hom_C,eval₂Hom_X',dif_pos hq]
    ring

theorem radial_kernel (s : ι → R) (hbk : b ≤ k) (j : ι) (u : R) (hu : u * s j = 1) :
    RingHom.ker (radialEval k b s) =
      highIdeal (R := R) (ι := ι) k b ⊔ radialIdeal k b s := by
  let Q := highIdeal (R := R) (ι := ι) k b ⊔ radialIdeal k b s
  let π := Ideal.Quotient.mk Q
  let back : MvPolynomial (Fin b) R →+* (MvPolynomial (Fin k × ι) R ⧸ Q) :=
    eval₂Hom (π.comp C) (fun q => π (C u * X (⟨q.val,lt_of_lt_of_le q.isLt hbk⟩,j)))
  have fac : back.comp (radialEval k b s) = π := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [back,radialEval,π]
    · rintro ⟨q,i⟩
      by_cases hq : q.val < b
      · have hm : C (s j) * X (q,i) - C (s i) * X (q,j) ∈ Q :=
          Ideal.mem_sup_right (Ideal.subset_span ⟨q,j,i,hq,rfl⟩)
        have he : π (C (s j)) * π (X (q,i)) = π (C (s i)) * π (X (q,j)) := by
          apply sub_eq_zero.mp
          simpa only [map_sub,map_mul] using (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
        have hi : π (C u) * π (C (s j)) = 1 := by
          rw [← map_mul,← map_mul,hu,map_one,map_one]
        simp only [RingHom.comp_apply,radialEval,eval₂Hom_X',dif_pos hq,map_mul,
          eval₂Hom_C,eval₂Hom_X',back]
        change π (C (s i)) * π (C u * X (q,j)) = π (X (q,i))
        rw [map_mul]
        calc
          _ = π (C u) * (π (C (s i)) * π (X (q,j))) := by ring
          _ = π (C u) * (π (C (s j)) * π (X (q,i))) := by rw [he]
          _ = _ := by rw [← mul_assoc,hi,one_mul]
      · have hm : X (q,i) ∈ Q :=
          Ideal.mem_sup_left (Ideal.subset_span ⟨q,i,Nat.le_of_not_gt hq,rfl⟩)
        simp only [RingHom.comp_apply,radialEval,eval₂Hom_X',dif_neg hq,map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π p = 0
    rw [← fac,RingHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]
  · exact high_radial_le_kernel s

theorem radial_surjective (s : ι → R) (hbk : b ≤ k) (j : ι) (u : R)
    (hu : u * s j = 1) : Function.Surjective (radialEval k b s) := by
  let back : MvPolynomial (Fin b) R →+* MvPolynomial (Fin k × ι) R :=
    eval₂Hom C (fun q => C u * X (⟨q.val,lt_of_lt_of_le q.isLt hbk⟩,j))
  have he : (radialEval k b s).comp back = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [radialEval,back]
    · intro q
      simp only [RingHom.comp_apply,back,eval₂Hom_X',map_mul,radialEval,eval₂Hom_C,
        eval₂Hom_X',dif_pos q.isLt,RingHom.id_apply]
      rw [← mul_assoc,← map_mul,hu,map_one,one_mul]
  intro p
  exact ⟨back p,DFunLike.congr_fun he p⟩

/-- The radial quotient is the polynomial algebra on the low scalar coefficients. -/
def radialQuotient (s : ι → R) (hbk : b ≤ k) (j : ι) (u : R) (hu : u * s j = 1) :
    (MvPolynomial (Fin k × ι) R ⧸
      (highIdeal (R := R) (ι := ι) k b ⊔ radialIdeal k b s)) ≃ₐ[R]
        MvPolynomial (Fin b) R :=
  { (Ideal.quotEquivOfEq (radial_kernel s hbk j u hu).symm).trans
      ((radialEval k b s).quotientKerEquivOfSurjective (radial_surjective s hbk j u hu)) with
    commutes' a := by
      change radialEval k b s (C a) = C a
      simp [radialEval] }

theorem radialQuotient_mk (s : ι → R) (hbk : b ≤ k) (j : ι) (u : R)
    (hu : u * s j = 1) (p : MvPolynomial (Fin k × ι) R) :
    radialQuotient s hbk j u hu (Ideal.Quotient.mk _ p) = radialEval k b s p := rfl

end
end RationalCurves.JetAlgebra
