import FanoThreefolds.NativeGenusNineRecognitionJetSpan

open MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open Leading
open GenusNine.Transversal (slot)

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- A general linear combination of the graph equations on the hyperplane z = 0. -/
def combination {D : Type*} [CommRing D] [Algebra k D]
    (c d : Six k) (t : Vec (Vec k)) (b l : Six D) (w : D) : D :=
  (∑ i, c i • cof b i) + (∑ i, d i • (cof l i - w * b i)) +
    ∑ i, ∑ j, t i j • (mat b * mat l) i j

private theorem combination_translate {D : Type*} [CommRing D] [Algebra k D]
    (c d : Six k) (t : Vec (Vec k)) (b l : Six D) (w δ : D) :
    combination c d t b l (w + δ) =
      combination c d t b l w - ∑ i, d i • (δ * b i) := by
  unfold combination
  simp only [add_mul,← sub_sub,smul_sub,Finset.sum_sub_distrib]
  abel

private theorem combination_linear {D : Type*} [CommRing D] [Algebra k D]
    (c : Six k) (t : Vec (Vec k)) (b l y : Six D) (w δ : D) :
    combination c 0 t b (l+y) (w + δ) =
      combination c 0 t b l w + ∑ i, ∑ j, t i j • (mat b * mat y) i j := by
  unfold combination
  simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero,mat_add,
    Matrix.mul_add,Matrix.add_apply,smul_add,Finset.sum_add_distrib,add_assoc]

private theorem mixed_column {D : Type*} [CommRing D] (x y : Six D) (δ : D)
    (diag : mat x * mat y = δ • (1 : Matrix (Fin 3) (Fin 3) D)) (j p q : Fin 3) :
    (mat (sq (mat x j)) * mat y) p q =
      if j = q then mat x j p * δ else 0 := by
  have h : (mat x * mat y) j q = if j = q then δ else 0 := by
    rw [diag,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> simp
  rw [Matrix.mul_apply]
  simp only [mat_sq,mul_assoc]
  rw [← Finset.mul_sum,← Matrix.mul_apply,h]
  split <;> simp

/-- Multiplying the column square by the leading linear block isolates a
single column of the mixed coefficient matrix. Each resulting triple of
quadratic forms is independent. -/
private theorem mixed_total (x y : Six (PlaneRing k)) (δ : PlaneRing k)
    (ind : LinearIndependent k x) (nz : δ ≠ 0)
    (diag : mat x * mat y = δ • (1 : Matrix (Fin 3) (Fin 3) (PlaneRing k)))
    (t : Vec (Vec k)) (van : ∀ b : Six (PlaneRing k),
      ∑ i, ∑ j, t i j • (mat b * mat y) i j = 0) : t = 0 := by
  funext p j
  have zero : (∑ i, t i j • mat x j i) * δ = 0 := by
    have h := van (sq (mat x j))
    simp only [mixed_column x y δ diag] at h
    rw [Finset.sum_mul]
    simpa only [smul_ite_zero,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      smul_mul_assoc] using h
  have inj : ∀ r, Function.Injective (slot r) := by
    have h : ∀ r a b : Fin 3, slot r a = slot r b → a = b := by decide
    exact fun r a b => h r a b
  have row : LinearIndependent k (mat x j) := ind.comp (slot j) (inj j)
  exact Fintype.linearIndependent_iff.mp row (fun i => t i j)
    ((mul_eq_zero.mp zero).resolve_right nz) p

private theorem first_total (c : Six k) (van : ∀ b : Six (PlaneRing k),
    ∑ i, c i • cof b i = 0) : c = 0 := by
  apply cof_total
  intro b
  let h : MvPolynomial (Fin 3) k →ₐ[k] k := aeval (fun _ : Fin 3 => (0 : k))
  have eq := congrArg h (van (C ∘ b))
  rw [cof_map,map_sum,map_zero] at eq
  simpa only [h,Function.comp_apply,map_smul,aeval_C,smul_eq_mul,Algebra.algebraMap_self_apply] using eq

theorem combination_zero {z w : V} {b l : Six V} (tests : Witnesses k z b l w)
    (c d : Six k) (t : Vec (Vec k))
    (van : ∀ ρ : V →ₗ[k] PlaneRing k, ρ z = 0 →
      combination c d t (ρ ∘ b) (ρ ∘ l) (ρ w) = 0) :
    c = 0 ∧ d = 0 ∧ t = 0 := by
  obtain ⟨π,hz,hb,hl,hw⟩ := tests.point
  have zd : d = 0 := by
    funext j
    obtain ⟨ρ,rz,rb⟩ := tests.free (Pi.single j 1)
    have sumz : (ρ + π) z = 0 := by simp only [LinearMap.add_apply,rz,hz,zero_add]
    have sb : (ρ + π) ∘ b = ρ ∘ b + π ∘ b := rfl
    have sl : (ρ + π) ∘ l = ρ ∘ l + π ∘ l := rfl
    have eq := van (ρ + π) sumz
    rw [sb,sl,hb,hl,add_zero,add_zero,LinearMap.add_apply,combination_translate,van ρ rz,
      rb,zero_sub,neg_eq_zero] at eq
    have h : d j • π w = 0 := by
      simpa [Pi.single_apply,mul_ite,smul_ite_zero] using eq
    exact (smul_eq_zero.mp h).resolve_right hw
  subst d
  obtain ⟨σ,x,δ,sz,sb,ind,nz,diag⟩ := tests.tangent
  have zt : t = 0 := by
    apply mixed_total x (σ ∘ l) δ ind nz diag
    intro a
    obtain ⟨ρ,rz,rb⟩ := tests.free a
    have sumz : (ρ + σ) z = 0 := by simp only [LinearMap.add_apply,rz,sz,zero_add]
    have vb : (ρ + σ) ∘ b = ρ ∘ b + σ ∘ b := rfl
    have vl : (ρ + σ) ∘ l = ρ ∘ l + σ ∘ l := rfl
    have eq := van (ρ + σ) sumz
    rw [vb,vl,sb,add_zero,LinearMap.add_apply,combination_linear,van ρ rz,zero_add,rb] at eq
    exact eq
  subst t
  refine ⟨first_total c ?_,rfl,rfl⟩
  intro a
  obtain ⟨ρ,rz,rb⟩ := tests.free a
  simpa only [combination,rb,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero] using van ρ rz


open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (One)

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Index := Fin 6 ⊕ (Fin 6 ⊕ Fin 3 × Fin 3)

variable {D : Type*} [CommRing D] {n : ℕ}

def value (z : D) (b l : Six D) (w : D) : Index → D
  | .inl i => cof b i - z * l i
  | .inr (.inl i) => cof l i - w * b i
  | .inr (.inr (i,j)) => (mat b * mat l) i j - if i = j then z*w else 0

theorem Graph.vanish {z w : D} {b l : Six D} (g : Graph z b l w) :
    ∀ i, value z b l w i = 0 := by
  rintro (i | i | ⟨i,j⟩)
  · exact sub_eq_zero.mpr (congrFun g.cof_b i)
  · exact sub_eq_zero.mpr (congrFun g.cof_l i)
  · rw [value,g.mix,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> simp

theorem map_value {E : Type*} [CommRing E] (f : D →+* E) (z : D) (b l : Six D) (w : D)
    (i : Index) : f (value z b l w i) = value (f z) (f ∘ b) (f ∘ l) (f w) i := by
  rcases i with i | i | ⟨i,j⟩
  · simp only [value,map_sub,map_mul,cof_map,Function.comp_apply]
  · simp only [value,map_sub,map_mul,cof_map,Function.comp_apply]
  · by_cases eq : i = j <;>
      simp only [value,map_sub,map_mul,Matrix.mul_apply,map_sum,mat_apply,Function.comp_apply,
        eq,if_true,if_false,map_zero]

noncomputable def quadrics (z : One k n) (b l : Six (One k n)) (w : One k n) (i : Index) :
    polyGrading k n 2 :=
  ⟨value z.val (fun t => (b t).val) (fun t => (l t).val) w.val i, by
    have h (x : One k n) : IsHomogeneous x.val 1 := x.property
    rcases i with i | i | ⟨i,j⟩
    · exact (homogeneous_cof _ (fun t => h (b t)) i).sub ((h z).mul (h (l i)))
    · exact (homogeneous_cof _ (fun t => h (l t)) i).sub ((h w).mul (h (b i)))
    · rw [value,Matrix.mul_apply]
      apply (polyGrading k n 2).sub_mem
      · exact Submodule.sum_mem _ fun a _ =>
          (h (b (slot i a))).mul (h (l (slot a j)))
      · split
        · exact (h z).mul (h w)
        · exact Submodule.zero_mem _⟩

theorem quadrics_val (z : One k n) (b l : Six (One k n)) (w : One k n)
    (i : Index) : (quadrics z b l w i).val =
      value z.val (fun t => (b t).val) (fun t => (l t).val) w.val i := rfl

theorem read_values [Algebra k D] (φ : MvPolynomial (Fin (n+1)) k →ₐ[k] D)
    (z : One k n) (b l : Six (One k n)) (w : One k n)
    (i : Index) : φ (quadrics z b l w i).val =
      value (φ z.val) (fun t => φ (b t).val) (fun t => φ (l t).val) (φ w.val) i :=
  map_value φ.toRingHom z.val (fun t => (b t).val) (fun t => (l t).val) w.val i

private theorem sum_test (b l : Six (PlaneRing k)) (w : PlaneRing k) (c : Index → k) :
    (∑ i, c i • value 0 b l w i) =
      combination (fun i => c (.inl i)) (fun i => c (.inr (.inl i)))
        (fun i j => c (.inr (.inr (i,j)))) b l w := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [combination,value,zero_mul,ite_self,sub_zero,add_assoc]

/-- Independence persists after making the three linear cuts, even though
the two symmetric blocks together use more coordinates than the system has. -/
theorem independent_quadrics {z w : One k n} {b l : Six (One k n)}
    (tests : Witnesses k z b l w) : LinearIndependent k (quadrics z b l w) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have v (ρ : One k n →ₗ[k] PlaneRing k) (zero : ρ z = 0) :
      combination (fun i => c (.inl i)) (fun i => c (.inr (.inl i)))
        (fun i j => c (.inr (.inr (i,j)))) (ρ ∘ b) (ρ ∘ l) (ρ w) = 0 := by
    have eq := congrArg (fun q : polyGrading k n 2 => onForms ρ q.val) h
    change onForms ρ (∑ i, c i • quadrics z b l w i).val = onForms ρ (0 : polyGrading k n 2).val at eq
    rw [← sum_test (ρ ∘ b) (ρ ∘ l) (ρ w) c]
    simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,map_zero,map_sum,
      map_smul,read_values,onForms_val,zero,Function.comp_def] using eq
  obtain ⟨a,d,t⟩ := combination_zero tests _ _ _ v
  rintro (i | i | ⟨i,j⟩)
  · exact congrFun a i
  · exact congrFun d i
  · exact congrFun (congrFun t i) j

noncomputable def indexEquiv : Fin 21 ≃ Index :=
  Fintype.equivOfCardEq (by simp [Index])

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
