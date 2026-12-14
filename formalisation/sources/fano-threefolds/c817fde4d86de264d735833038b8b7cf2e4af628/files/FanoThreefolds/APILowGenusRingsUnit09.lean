import FanoThreefolds.APILowGenusRingsTarget
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.BigOperators.Fin

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.API20261207
noncomputable section
variable {k : Type u} [Field k] {n : ℕ}

/-- Read the final cover variable as the univariate indeterminate. -/
def lastPolynomial (k : Type u) [Field k] (n : ℕ) :
    MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  (MvPolynomial.renameEquiv k finSuccEquivLast).trans (MvPolynomial.optionEquivLeft k (Fin n))

theorem lastPolynomial_X : lastPolynomial k n (X (Fin.last n)) = Polynomial.X := by
  simp [lastPolynomial,renameEquiv_apply,finSuccEquivLast_last]

theorem lastPolynomial_base (p : MvPolynomial (Fin n) k) :
    lastPolynomial k n (rename Fin.castSucc p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lastPolynomial,renameEquiv_apply]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, map_mul, rename_X]
    congr 1
    simp [lastPolynomial, renameEquiv_apply, finSuccEquivLast_castSucc]

def coverEquation (p : MvPolynomial (Fin n) k) : MvPolynomial (Fin (n+1)) k :=
  X (Fin.last n)^2 - rename Fin.castSucc p

private theorem last_missing (a : Fin n →₀ ℕ) : a.mapDomain Fin.castSucc (Fin.last n) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨i,hi⟩ => Fin.castSucc_ne_last i hi)

theorem base_noCover (p : MvPolynomial (Fin n) k) : NoCoverVariable (Fin.last n) (rename Fin.castSucc p) := by
  classical
  intro d hd
  rw [support_rename_of_injective (Fin.castSucc_injective n)] at hd
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
  exact last_missing a

private theorem base_of_ne_square {p : MvPolynomial (Fin n) k} {d : Fin (n+1) →₀ ℕ}
    (mem : d ∈ (coverEquation p).support) (ne : d ≠ Finsupp.single (Fin.last n) 2) :
    d ∈ (rename Fin.castSucc p).support := by
  classical
  by_contra no
  apply (MvPolynomial.mem_support_iff.mp mem)
  simp [coverEquation,coeff_sub, coeff_X_pow,ne,Ne.symm ne,notMem_support_iff.mp no]

theorem coverEquation_shape (p : MvPolynomial (Fin n) k) : DoubleEquation (Fin.last n) (coverEquation p) := by
  classical
  have miss : Finsupp.single (Fin.last n) 2 ∉ (rename Fin.castSucc p).support := by
    intro h
    have eq := base_noCover p _ h
    simp at eq
  exact ⟨by simp [coverEquation,coeff_sub,coeff_X_pow,notMem_support_iff.mp miss],
    fun _ h ne => base_noCover p _ (base_of_ne_square h ne)⟩

theorem base_weight {D : ℕ} (w : ℕ) (p : MvPolynomial (Fin n) k) (hp : p.IsHomogeneous D)
    (d : Fin (n+1) →₀ ℕ) (mem : d ∈ (rename Fin.castSucc p).support) :
    ∑ i : Fin (n+1), d i * (if i.val = n then w else 1) = D := by
  classical
  rw [support_rename_of_injective (Fin.castSucc_injective n)] at mem
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp mem
  rw [Fin.sum_univ_castSucc, last_missing, zero_mul,add_zero]
  calc
    _ = ∑ i : Fin n, a i := Finset.sum_congr rfl fun i _ => by
      simp [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n), i.isLt.ne]
    _ = D := by
      rw [hp.degree_eq_sum_deg_support ha]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Finsupp.notMem_support_iff.mp hx)).symm

theorem coverEquation_weight (w : ℕ) (p : MvPolynomial (Fin n) k) (hp : p.IsHomogeneous (w+w))
    (d : Fin (n+1) →₀ ℕ) (mem : d ∈ (coverEquation p).support) :
    ∑ i : Fin (n+1), d i * (if i.val = n then w else 1) = w+w := by
  classical
  by_cases eq : d = Finsupp.single (Fin.last n) 2
  · subst d
    rw [Fin.sum_univ_castSucc]
    simp [Finsupp.single_apply, fun i : Fin n => (Fin.castSucc_ne_last i).symm, two_mul]
  · exact base_weight w p hp d (base_of_ne_square mem eq)

variable {S : Type v} [CommRing S] [Algebra k S]

def coverMap (φ : MvPolynomial (Fin n) k →ₐ[k] S) (z : S) : MvPolynomial (Fin (n+1)) k →ₐ[k] S :=
  (Polynomial.aevalTower φ z).comp (lastPolynomial k n).toAlgHom

theorem coverMap_last (φ : MvPolynomial (Fin n) k →ₐ[k] S) (z : S) : coverMap φ z (X (Fin.last n)) = z := by
  change Polynomial.aevalTower φ z (lastPolynomial k n _) = _
  rw [lastPolynomial_X,Polynomial.aevalTower_X]

theorem coverMap_base (φ : MvPolynomial (Fin n) k →ₐ[k] S) (z : S) (a : MvPolynomial (Fin n) k) :
    coverMap φ z (rename Fin.castSucc a) = φ a := by
  change Polynomial.aevalTower φ z (lastPolynomial k n _) = _
  rw [lastPolynomial_base,Polynomial.aevalTower_C]

/-- Division by the distinguished monic quadratic reduces an arbitrary relation to two
base coefficients. Their independence computes the entire ideal kernel. -/
theorem coverMap_kernel (φ : MvPolynomial (Fin n) k →ₐ[k] S) (z : S) (p : MvPolynomial (Fin n) k)
    (square : z^2 = φ p) (ind : ∀ a b, z * φ b = φ a → φ b = 0) :
    RingHom.ker (coverMap φ z).toRingHom = (RingHom.ker φ.toRingHom).map (rename Fin.castSucc).toRingHom ⊔
      Ideal.span {coverEquation p} := by
  let B := MvPolynomial (Fin n) k
  let e := lastPolynomial k n
  let g := coverMap φ z
  let D : Polynomial B := Polynomial.X^2 - Polynomial.C p
  let J := (RingHom.ker φ.toRingHom).map (rename Fin.castSucc).toRingHom ⊔ Ideal.span {coverEquation p}
  have c (x : B) : e.symm (Polynomial.C x) = rename Fin.castSucc x := e.symm_apply_eq.mpr (lastPolynomial_base x).symm
  have y : e.symm Polynomial.X = X (Fin.last n) := e.symm_apply_eq.mpr lastPolynomial_X.symm
  have d : e.symm D = coverEquation p := by simp only [D,map_sub,map_pow,y,c,coverEquation]
  have gd : g (coverEquation p) = 0 := by
    simp only [g,coverEquation,map_sub,map_pow,coverMap_last,coverMap_base,square,sub_self]
  apply le_antisymm
  · intro x hx
    have hd := Polynomial.monic_X_pow_sub_C p (by decide : 2 ≠ 0)
    have deg : D.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    have ltD := Polynomial.natDegree_modByMonic_lt (e x) hd (show D ≠ 1 by intro h; rw [h,Polynomial.natDegree_one] at deg; contradiction)
    change ((e x) %ₘ D).natDegree < D.natDegree at ltD
    rw [deg] at ltD
    obtain ⟨b,a,rem⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ ltD)
    have eq := congrArg e.symm (Polynomial.modByMonic_add_div (e x) D)
    rw [rem,map_add,map_add,map_mul,map_mul,c,c,y,d,e.symm_apply_apply] at eq
    have zero := congrArg g eq
    change g x = 0 at hx
    rw [map_add,map_add,map_mul,map_mul,gd,zero_mul,add_zero,hx] at zero
    change coverMap φ z _ * coverMap φ z _ + coverMap φ z _ = 0 at zero
    rw [coverMap_base,coverMap_last,coverMap_base] at zero
    have bz := ind (-a) b (by rw [map_neg]; linear_combination zero)
    have az : φ a = 0 := by simpa only [bz,zero_mul,zero_add] using zero
    have base {f : B} (hf : φ f = 0) : rename Fin.castSucc f ∈ J :=
      (show (RingHom.ker φ.toRingHom).map (rename Fin.castSucc).toRingHom ≤ J from le_sup_left)
        (Ideal.mem_map_of_mem _ hf)
    rw [←eq]
    exact J.add_mem (J.add_mem (Ideal.mul_mem_right _ _ (base bz)) (base az))
      (Ideal.mul_mem_right _ _ ((show Ideal.span {coverEquation p} ≤ J from le_sup_right) (Ideal.subset_span (Set.mem_singleton _))))
  · apply sup_le
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a h
      exact (coverMap_base φ z a).trans h
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr gd)

end
end FanoThreefolds.PanelE.API20261207

