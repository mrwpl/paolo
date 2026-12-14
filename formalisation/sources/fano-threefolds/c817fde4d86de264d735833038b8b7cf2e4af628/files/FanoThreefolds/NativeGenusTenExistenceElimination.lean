import FanoThreefolds.NativeGenusTenExistenceGenericMinor

open MvPolynomial
universe u v w
namespace FanoThreefolds.PanelE.GenusTen.Existence.Chart
noncomputable section
variable {k : Type u} [Field k]

/-- If no field-valued zero of I has independent parameters, then I contains
a nonzero polynomial in those parameters. Use the residue field of a prime
disjoint from the nonzero parameter polynomials for the contrapositive. -/
theorem eliminate {ι : Type*} {A : Type v} [CommRing A] [Algebra k A]
    (s : ι → A) (I : Ideal A)
    (bad : ∀ (K : Type v) [Field K] [Algebra k K] (φ : A →ₐ[k] K),
      (∀ f ∈ I, φ f = 0) → ¬ AlgebraicIndependent k (fun i => φ (s i))) :
    ∃ p : MvPolynomial ι k, p ≠ 0 ∧ aeval s p ∈ I := by
  classical
  by_contra! hn
  let S := (nonZeroDivisors (MvPolynomial ι k)).map (aeval s).toMonoidHom
  have dis : Disjoint (I : Set A) S := by
    apply Set.disjoint_left.mpr
    rintro _ hi ⟨p,hp,rfl⟩
    exact hn p (nonZeroDivisors.ne_zero hp) hi
  obtain ⟨q,hq,hsub,hd⟩ := Ideal.exists_le_prime_disjoint I S dis
  letI := hq
  let K := q.ResidueField
  let φ := IsScalarTower.toAlgHom k A K
  apply bad K φ (fun _ hf => Ideal.algebraMap_residueField_eq_zero.mpr (hsub hf))
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  by_contra pn
  rw [← comp_aeval_apply s φ] at hp
  exact Set.disjoint_left.mp hd (Ideal.algebraMap_residueField_eq_zero.mp hp)
    (show aeval s p ∈ S from ⟨p, mem_nonZeroDivisors_of_ne_zero pn, rfl⟩)

variable {J σ R T : Type*} [Fintype J] [Fintype σ] [CommRing R] [CommRing T]
  [Algebra k R] [Algebra k T] {m : ℕ}

abbrev minor (b : J → MvPolynomial σ k) (a : Fin m × J → R) (x : σ → R)
    (e : Fin m ↪ σ) := ((gradient b a x).submatrix e id).det

theorem map_value (φ : R →ₐ[k] T) (b : J → MvPolynomial σ k)
    (a : Fin m × J → R) (x : σ → R) (i : Fin m) :
    φ (value b a x i) = value b (fun j => φ (a j)) (fun v => φ (x v)) i := by
  simp only [value, map_sum, map_mul, comp_aeval_apply]

theorem map_minor (φ : R →ₐ[k] T) (b : J → MvPolynomial σ k)
    (a : Fin m × J → R) (x : σ → R) (e : Fin m ↪ σ) :
    φ (minor b a x e) = minor b (fun j => φ (a j)) (fun v => φ (x v)) e := by
  change φ.toRingHom _ = _
  rw [minor, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change φ (∑ t, a (j,t) * aeval x (pderiv (e i) (b t))) =
    ∑ t, φ (a (j,t)) * aeval (fun v => φ (x v)) (pderiv (e i) (b t))
  simp only [map_sum, map_mul, comp_aeval_apply]

/-- A single polynomial over the ground field excludes critical points of
this linear system after every extension of fields. -/
theorem avoid_critical [CharZero k] (m : ℕ) (b : J → MvPolynomial σ k)
    (t : J) (ht : b t = 1) :
    ∃ p : MvPolynomial (Fin m × J) k, p ≠ 0 ∧
      ∀ (K : Type w) [Field K] [Algebra k K] (a : Fin m × J → K) (x : σ → K),
        aeval a p ≠ 0 → (∀ i, value b a x i = 0) → ∃ e, minor b a x e ≠ 0 := by
  classical
  let P := MvPolynomial ((Fin m × J) ⊕ σ) k
  let s : Fin m × J → P := fun i => MvPolynomial.X (Sum.inl i)
  let y : σ → P := fun v => MvPolynomial.X (Sum.inr v)
  let I : Ideal P := Ideal.span (Set.range (value b s y) ∪ Set.range (minor b s y))
  obtain ⟨p,hp,hI⟩ := eliminate (k := k) s I fun K _ _ φ hφ hind => by
    have zero (i : Fin m) : value b (fun j => φ (s j)) (fun v => φ (y v)) i = 0 :=
      (map_value φ b s y i).symm.trans
        (hφ _ (Ideal.subset_span (Or.inl ⟨i,rfl⟩)))
    obtain ⟨e,he⟩ := generic_minor b t ht _ _ hind zero
    exact he ((map_minor φ b s y e).symm.trans
      (hφ _ (Ideal.subset_span (Or.inr ⟨e,rfl⟩))))
  refine ⟨p,hp,?_⟩
  intro K _ _ a x hn hz
  by_contra! failed
  let φ : P →ₐ[k] K := aeval (Sum.elim a x)
  have left : (fun j => φ (s j)) = a :=
    funext fun j => MvPolynomial.aeval_X (R := k) (Sum.elim a x) (Sum.inl j)
  have right : (fun v => φ (y v)) = x :=
    funext fun v => MvPolynomial.aeval_X (R := k) (Sum.elim a x) (Sum.inr v)
  have sub : I ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (⟨i,rfl⟩ | ⟨e,rfl⟩)
    · change φ (value b s y i) = 0
      rw [map_value, left, right]
      exact hz i
    · change φ (minor b s y e) = 0
      rw [map_minor, left, right]
      exact failed e
  have van : φ (aeval s p) = 0 := RingHom.mem_ker.mp (sub hI)
  have hit : aeval (fun j => φ (s j)) p = 0 := (comp_aeval_apply s φ p).symm.trans van
  rw [left] at hit
  exact hn hit

end
end FanoThreefolds.PanelE.GenusTen.Existence.Chart
