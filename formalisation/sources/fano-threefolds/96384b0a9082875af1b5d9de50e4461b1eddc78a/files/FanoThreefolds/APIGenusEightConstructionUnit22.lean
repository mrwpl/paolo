import FanoThreefolds.APIGenusEightConstructionUnit21

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Jets
variable {k : Type u} [Field k] {m : ℕ}

/-- Eliminate parameters by passing to a residue field at a prime disjoint from all nonzero parameter polynomials. -/
private theorem eliminate {R : Type v} [CommRing R] [Algebra k R] (s : Fin m → R)
    (h : ∀ (K : Type v) [Field K] [Algebra k K] (φ : R →ₐ[k] K), ¬ AlgebraicIndependent k (fun i => φ (s i))) :
    ∃ p : MvPolynomial (Fin m) k, p ≠ 0 ∧ aeval s p = 0 := by
  classical
  by_contra! hn
  let S := (nonZeroDivisors (MvPolynomial (Fin m) k)).map (aeval s).toMonoidHom
  have dis : Disjoint ((⊥ : Ideal R) : Set R) S := by
    apply Set.disjoint_left.mpr; rintro _ hz ⟨p,hp,rfl⟩
    exact hn p (nonZeroDivisors.ne_zero hp) (Ideal.mem_bot.mp hz)
  obtain ⟨q,hq,_,hd⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S dis
  letI := hq
  let K := q.ResidueField
  let φ := IsScalarTower.toAlgHom k R K
  apply h K φ
  rw [algebraicIndependent_iff_injective_aeval,injective_iff_map_eq_zero]
  intro p hp
  by_contra pn
  rw [← comp_aeval_apply s φ] at hp
  exact Set.disjoint_left.mp hd (Ideal.algebraMap_residueField_eq_zero.mp hp) (show aeval s p ∈ S from ⟨p,mem_nonZeroDivisors_of_ne_zero pn,rfl⟩)

private theorem ev {B ι : Type*} (x : ι → B → k) (p : MvPolynomial ι k) (b : B) : (aeval x p) b = eval (fun i => x i b) p := (comp_aeval_apply x (Pi.evalAlgHom k (fun _ => k) b) p).trans (by simp only [aeval_eq_eval]; rfl)

variable {σ : Type v} [Fintype σ]
private noncomputable abbrev jac {R : Type*} [CommRing R] [Algebra k R] (f : Fin m → MvPolynomial σ k) (g : MvPolynomial σ k) (x : σ → R) (s : Fin m → R) (e : Fin m ↪ σ) := ((gradient f g x s).submatrix e id).det

private theorem jac_natural {R T : Type*} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T] (φ : R →ₐ[k] T) (f : Fin m → MvPolynomial σ k) (g : MvPolynomial σ k) (x : σ → R) (s : Fin m → R) (e : Fin m ↪ σ) : φ (jac f g x s e) = jac f g (fun i => φ (x i)) (fun i => φ (s i)) e := by
  change φ.toRingHom _ = _
  rw [jac,RingHom.map_det]; apply congrArg Matrix.det; ext i j
  change φ (aeval x _ - s j * aeval x _) = _; rw [map_sub,map_mul,comp_aeval_apply,comp_aeval_apply]; rfl

/-- A nonzero parameter polynomial cuts out a closed set containing all critical values on this cell off the base locus. -/
theorem avoid_critical [CharZero k] (f : Fin m → MvPolynomial σ k) (g : MvPolynomial σ k) :
    ∃ p : MvPolynomial (Fin m) k, p ≠ 0 ∧ ∀ (s : Fin m → k) (x : σ → k), eval s p ≠ 0 → eval x g ≠ 0 →
      (∀ i, eval x (f i) = s i * eval x g) → ∃ e : Fin m ↪ σ, ((gradient f g x s).submatrix e id).det ≠ 0 := by
  classical
  let B := {b : (Fin m → k) × (σ → k) // eval b.2 g ≠ 0 ∧ (∀ i, eval b.2 (f i) = b.1 i * eval b.2 g) ∧ ∀ e, jac f g b.2 b.1 e = 0}
  let R := B → k
  let X (j : σ) : R := fun b => b.val.2 j
  let S (j : Fin m) : R := fun b => b.val.1 j
  let π (b : B) : R →ₐ[k] k := Pi.evalAlgHom k (fun _ => k) b
  have unit : IsUnit (aeval X g) := by
    apply isUnit_iff_exists_inv.mpr; refine ⟨fun b => ((aeval X g) b)⁻¹,?_⟩
    funext b; change (aeval X g) b * ((aeval X g) b)⁻¹ = 1
    rw [ev]; exact mul_inv_cancel₀ b.prop.1
  have eqs (i : Fin m) : aeval X (f i) = S i * aeval X g := by funext b; rw [ev,Pi.mul_apply,ev]; exact b.prop.2.1 i
  have crit (e : Fin m ↪ σ) : jac f g X S e = 0 := by funext b; exact (jac_natural (π b) f g X S e).trans (b.prop.2.2 e)
  obtain ⟨p,hp,h⟩ := eliminate S fun K _ _ φ hs => by
    let x (j : σ) := φ (X j)
    let s (i : Fin m) := φ (S i)
    have hg : aeval x g ≠ 0 := (comp_aeval_apply X φ g) ▸ (unit.map φ.toMonoidHom).ne_zero
    have hf (i : Fin m) : aeval x (f i) = s i * aeval x g := by simpa only [x,s,←comp_aeval_apply,map_mul] using congrArg φ (eqs i)
    obtain ⟨e,he⟩ := generic_minor f g x s hs hg hf
    exact he ((jac_natural φ f g X S e).symm.trans ((congrArg φ (crit e)).trans (map_zero φ)))
  refine ⟨p,hp,fun s x hn hg hf => ?_⟩
  by_contra! hh
  let b : B := ⟨(s,x),hg,hf,hh⟩
  exact hn ((ev S p b).symm.trans (congrFun h b))
end FanoThreefolds.PanelE.API20261208.GenusEight.Jets
