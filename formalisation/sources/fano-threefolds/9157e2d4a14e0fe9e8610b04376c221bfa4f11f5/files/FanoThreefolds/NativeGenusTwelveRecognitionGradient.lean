import FanoThreefolds.NativeGenusTwelveRecognitionPivot

/-! The linearization of the nine alternating equations on the full frame
space. This part takes place over arbitrary commutative rings. -/

namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Pivot
noncomputable section
open GenusTwelve (Column Form Net mapNet rowPair pairRows)
open Augmented
open scoped Matrix

variable {R : Type*} [CommRing R]

def front : Three → Three := ![0,0,1]
def back : Three → Three := ![1,2,2]

/-- Pair index first, then the index of the alternating form. -/
def values (B : Net R) (X : FrameM R) : BlockSlots → R :=
  fun i => rowPair (B i.2) X (front i.1) (back i.1)

theorem values_apply (B : Net R) (X : FrameM R) (i t : Three) :
    values B X (i,t) = pairRows B X (t,i) := by
  fin_cases i <;> rfl

def second (g : Block R) : Block R := Matrix.of fun i j =>
  g (front i) (front j) * g (back i) (back j) -
    g (front i) (back j) * g (back i) (front j)

theorem second_det (g : Block R) : (second g).det = g.det^2 := by
  simp [second,front,back,Three,Matrix.det_fin_three]
  <;> ring

private theorem pair_transform (B : Form R) (X : FrameM R) (g : Block R) (i : Three) :
    rowPair B (g * X) (front i) (back i) =
      ∑ j, second g i j * rowPair B X (front j) (back j) := by
  unfold rowPair
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases hp : p.1 < p.2
  · simp [hp,second,Matrix.mul_apply,Three,Fin.sum_univ_succ,front,back]
    <;> ring
  · simp [hp]

theorem values_transform (B : Net R) (X : FrameM R) (g : Block R) :
    values B (g * X) = pre 3 (second g) *ᵥ values B X := by
  funext ⟨i,t⟩
  have e := pair_transform (B t) X g i
  exact e.trans (by simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,pre,
    Matrix.blockDiagonal_apply,ite_mul,values])

private def polarEntry (X : FrameM R) (a b : Three) (p : Fin 7 × Fin 7) : Slots → R :=
  X a p.1 • Pi.single (b,p.2) 1 + X b p.2 • Pi.single (a,p.1) 1 -
    (X a p.2 • Pi.single (b,p.1) 1 + X b p.1 • Pi.single (a,p.2) 1)

def row (B : Form R) (X : FrameM R) (a b : Three) : Slots → R :=
  ∑ p : Fin 7 × Fin 7, if p.1 < p.2 then B p.1 p.2 • polarEntry X a b p else 0

def gradient (B : Net R) (X : FrameM R) : Matrix BlockSlots Slots R :=
  Matrix.of fun i => row (B i.2) X (front i.1) (back i.1)

theorem gradient_map {S : Type*} [CommRing S] (φ : R →+* S) (B : Net R) (X : FrameM R) :
    (gradient B X).map φ = gradient (mapNet φ B) (X.map φ) := by
  ext i j
  simp only [gradient,Matrix.map_apply,Matrix.of_apply,row,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : p.1 < p.2
  · simp only [if_pos h,polarEntry,mapNet,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      Pi.single_apply,Matrix.map_apply,smul_eq_mul,map_mul,map_add,map_sub]
    split_ifs <;> simp
  · simp [h]

private theorem row_value (B : Form R) (X H : FrameM R) (a b : Three) :
    Fintype.linearCombination R (flat H) (row B X a b) =
      rowPair B (X + H) a b - rowPair B X a b - rowPair B H a b := by
  rw [row,map_sum]
  unfold rowPair
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : p.1 < p.2
  · simp only [if_pos h,polarEntry,map_smul,map_add,map_sub,Fintype.linearCombination_apply_single,
      Matrix.add_apply,flat,smul_eq_mul]
    ring
  · simp [h]

theorem gradient_flat (B : Net R) (X H : FrameM R) :
    gradient B X *ᵥ flat H = values B (X+H) - values B X - values B H := by
  funext i
  refine Eq.trans ?_ (row_value (B i.2) X H (front i.1) (back i.1))
  rfl

theorem gradient_pre (B : Net R) (X : FrameM R) (g : Block R) :
    gradient B (g * X) * pre 7 g = pre 3 (second g) * gradient B X := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨H,rfl⟩ := unflat v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,pre_vec,gradient_flat,gradient_flat,
    ← Matrix.mul_add, values_transform,values_transform,values_transform,Matrix.mulVec_sub,
    Matrix.mulVec_sub]

theorem gradient_post (B : Net R) (X : FrameM R) (zero : values B X = 0) :
    gradient B X * post X = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨g,rfl⟩ := unflat v
  have h : X + g * X = (1 + g) * X := by rw [Matrix.add_mul,Matrix.one_mul]
  rw [← Matrix.mulVec_mulVec,post_vec,gradient_flat,h,values_transform,values_transform,
    zero,Matrix.mulVec_zero,Matrix.mulVec_zero,Matrix.zero_mulVec,sub_zero,sub_zero]

section Differential
variable {A M : Type*} [CommRing A] [Algebra A R]
  [AddCommGroup M] [Module A M] [Module R M]

theorem row_differential (δ : Derivation A R M) (B : Form R) (X : FrameM R)
    (const : ∀ i j, δ (B i j) = 0) (a b : Three) :
    Fintype.linearCombination R (diff δ X) (row B X a b) = δ (rowPair B X a b) := by
  rw [row,map_sum,rowPair,map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : p.1 < p.2
  · simp only [if_pos h,polarEntry,map_smul,map_add,map_sub,Fintype.linearCombination_apply_single,
      one_smul,diff,δ.leibniz,const,smul_zero,add_zero]
  · simp [h]

theorem gradient_differential (δ : Derivation A R M) (B : Net R) (X : FrameM R)
    (const : ∀ t i j, δ (B t i j) = 0) :
    act (gradient B X) (diff δ X) = δ ∘ values B X := by
  funext i
  exact (row_differential δ (B i.2) X (const i.2) (front i.1) (back i.1))

end Differential

abbrev Constraints := BlockSlots ⊕ BlockSlots
abbrev Rows := Constraints ⊕ Three

def indexOrder : Rows ≃ Slots := Fintype.equivOfCardEq (by simp [Rows,Constraints,BlockSlots,Three,Slots])

def system (B : Net R) (X : FrameM R) (q : Column) : Matrix Constraints Slots R :=
  stack (gradient B X) (read R q)

theorem system_map {S : Type*} [CommRing S] (φ : R →+* S) (B : Net R) (X : FrameM R)
    (q : Column) :
    (system B X q).map φ = system (mapNet φ B) (X.map φ) q := by
  ext i j
  cases i with
  | inl i => exact congrFun (congrFun (gradient_map φ B X) i) j
  | inr i =>
    change φ (read R q i j) = read S q i j
    simp only [read,post,sel,Matrix.of_apply,Matrix.submatrix_apply,Matrix.one_apply]
    split_ifs <;> simp

theorem system_differential {A M : Type*} [CommRing A] [Algebra A R]
    [AddCommGroup M] [Module A M] [Module R M] (δ : Derivation A R M)
    (B : Net R) (X : FrameM R) (q : Column) (const : ∀ t i j, δ (B t i j) = 0)
    (van : values B X = 0) (norm : X * sel R q = 1) :
    act (system B X q) (diff δ X) = 0 := by
  have e : act (gradient B X) (diff δ X) = 0 := by
    rw [gradient_differential δ B X const,van]
    funext j
    exact map_zero δ
  funext i
  cases i with
  | inl i => exact congrFun e i
  | inr i => exact congrFun (diff_read δ q X norm) i

/-- Nine alternating conditions contribute weight six, whereas the ambient
matrix contributes weight seven. The difference is one Plücker factor. -/
theorem transform (B : Net R) (X N : FrameM R) (q r : Column) (g d : Block R)
    (dg : d * g = 1) (nq : N * sel R q = g) (nr : N * sel R r = 1)
    (eq : N = g * X) (van : values B N = 0)
    (V : Matrix Three Slots R) :
    delta indexOrder (system B X q) (V * shift q r N g) =
      g.det * delta indexOrder (system B N r) V := by
  let C := pre 3 (second g)
  let D := Matrix.fromBlocks C 0 0 (1 : Matrix BlockSlots BlockSlots R)
  have hc : D.det = g.det^6 := by
    rw [show D.det = C.det * (1 : Matrix BlockSlots BlockSlots R).det from
      Matrix.det_fromBlocks_zero₂₁ _ _ _, Matrix.det_one,mul_one]
    dsimp only [C]
    rw [det_pre,second_det,← pow_mul]
  have grad : gradient B N * pre 7 g = C * gradient B X := by
    rw [eq]
    exact gradient_pre B X g
  have e : system B N r * shift q r N g = D * system B X q :=
    join_change _ _ _ _ _ _ (shift_equations q r N g _ _ _ (gradient_post B N van) grad)
      (shift_read q r N g nr)
  have h := delta_change indexOrder _ _ _ _ e V
  rw [hc,shift_det q r N g d dg nq nr,pow_succ (g.det) 6] at h
  have unit : IsUnit g.det := isUnit_iff_exists_inv'.mpr
    ⟨d.det,by rw [← Matrix.det_mul,dg,Matrix.det_one]⟩
  apply (unit.pow 6).mul_right_inj.mp
  rw [← h]
  ring

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Pivot
