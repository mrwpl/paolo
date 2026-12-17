import FanoThreefolds.NativeGenusTwelveConstructionReferenceCurve
import Mathlib.RingTheory.AdjoinRoot

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable (k : Type u) [Field k]

def slicePoly : Polynomial k :=
  Polynomial.C 32768 * Polynomial.X ^ 22 + (Polynomial.C 368 * Polynomial.X ^ 11 + 1)
abbrev Root := AdjoinRoot (slicePoly k)
abbrev root := AdjoinRoot.root (slicePoly k)

theorem slicePoly_degree [CharZero k] : (slicePoly k).natDegree = 22 := by
  have head := Polynomial.natDegree_C_mul_X_pow 22 (32768 : k) (by norm_num)
  have tail := Polynomial.natDegree_C_mul_X_pow_le (368 : k) 11
  rw [slicePoly,Polynomial.natDegree_add_eq_left_of_natDegree_lt,head]
  apply lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
  rw [head,Polynomial.natDegree_one]
  exact max_lt (lt_of_le_of_lt tail (by decide)) (by decide)

theorem root_rank [CharZero k] : Module.finrank k (Root k) = 22 :=
  (finrank_quotient_span_eq_natDegree (f := slicePoly k)).trans (slicePoly_degree k)

theorem slicePoly_eval {A : Type v} [CommRing A] (κ : k →+* A) (v : A) :
    (slicePoly k).eval₂ κ v = slicePolynomial v := by
  simp only [slicePoly,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_one,slicePolynomial,
    add_assoc]
  simp only [map_ofNat]

theorem root_zero : slicePolynomial (root k) = 0 := by
  rw [← slicePoly_eval k (AdjoinRoot.of (slicePoly k))]
  exact AdjoinRoot.eval₂_root _

def rootMap : BRing k →+* Root k :=
  eval₂Hom (AdjoinRoot.of (slicePoly k)) (fun i => ![root k,sliceEntry (root k)] i.down)

theorem rootMap_C (a : k) : rootMap k (C a) = AdjoinRoot.of (slicePoly k) a := by
  rw [rootMap,eval₂Hom_C]

theorem rootMap_X (i : Fin 2) :
    rootMap k (bX k i) = ![root k,sliceEntry (root k)] i := by
  rw [rootMap,bX,eval₂Hom_X']

theorem rootMap_surjective : Function.Surjective (rootMap k) := by
  let g := Polynomial.eval₂RingHom C (bX k 0)
  have eq : (rootMap k).comp g = AdjoinRoot.mk (slicePoly k) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,show g (Polynomial.C a) = C a from Polynomial.eval₂_C _ _,
        rootMap_C] <;> rfl
    · rw [RingHom.comp_apply,show g Polynomial.X = bX k 0 from Polynomial.eval₂_X _ _]
      exact rootMap_X k 0
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨g p,DFunLike.congr_fun eq p⟩

abbrev sliceRelations : Ideal (BRing k) :=
  Ideal.span {curveResidual k} ⊔ Ideal.span {curveEquation k}

theorem kills_slice {A : Type v} [CommRing A] (φ : BRing k →+* A) :
    sliceRelations k ≤ RingHom.ker φ ↔
      rValue (φ (bX k 0)) (φ (bX k 1)) = 0 ∧ residual (φ (bX k 0)) (φ (bX k 1)) = 0 := by
  simp only [sliceRelations,sup_le_iff,Ideal.span_le,Set.singleton_subset_iff,
    SetLike.mem_coe,RingHom.mem_ker,curveResidual,curveEquation,rValue,residual,map_sub,map_mul,map_add,map_pow,
    map_ofNat,map_one]
  exact and_comm

/-- The two equations in k[v,d] give the full kernel of evaluation at the
universal root, including all multiplicities. -/
theorem rootMap_kernel : RingHom.ker (rootMap k) = sliceRelations k := by
  have kill : sliceRelations k ≤ RingHom.ker (rootMap k) := by
    apply (kills_slice k _).mpr
    have h₀ : rootMap k (bX k 0) = root k := rootMap_X k 0
    have h₁ : rootMap k (bX k 1) = sliceEntry (root k) := rootMap_X k 1
    rw [h₀,h₁,rValue_sliceEntry,residual_sliceEntry,root_zero,mul_zero,neg_zero]
    exact ⟨rfl,rfl⟩
  let π := Ideal.Quotient.mk (sliceRelations k)
  have incl : sliceRelations k ≤ RingHom.ker π := (Ideal.mk_ker (I := sliceRelations k)).ge
  obtain ⟨hr,hs⟩ := (kills_slice k π).mp incl
  have d := sliceEntry_eq hr hs
  have h : slicePolynomial (π (bX k 0)) = 0 := by
    rw [d,residual_sliceEntry] at hs
    exact neg_eq_zero.mp hs
  let κ := π.comp C
  have hz : (slicePoly k).eval₂ κ (π (bX k 0)) = 0 := (slicePoly_eval k _ _).trans h
  let g := AdjoinRoot.lift κ (π (bX k 0)) hz
  have eq : g.comp (rootMap k) = π := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,rootMap_C]
      exact AdjoinRoot.lift_of hz
    · rintro ⟨i⟩
      change g (rootMap k (bX k i)) = π (bX k i)
      rw [rootMap_X]
      have hg : g (root k) = π (bX k 0) := AdjoinRoot.lift_root hz
      fin_cases i
      · exact hg
      · change g (sliceEntry (root k)) = π (bX k 1)
        rw [d]
        simp [sliceEntry,hg,map_ofNat]
  apply le_antisymm _ kill
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π x = 0
  rw [← eq,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
