import FanoThreefolds.NativeGenusTwelveRecognitionGradient
import FanoThreefolds.NativeGenusTwelveConstructionPresentation
import FanoThreefolds.APIGenusEightConstructionUnit20

/-! The native Jacobian has a nonzero maximal minor precisely when
the eighteen frame and polar rows can be completed by three coordinate rows. -/

open AlgebraicGeometry MvPolynomial
open FanoThreefolds.PanelE.API20261208.GenusEight.Jets (minor_iff)
open scoped Matrix
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Pivot
noncomputable section
open GenusTwelve (Column ChartVars Net mapNet Polys universalFrame equations)
open Augmented

def slot (q : Column) (a : ChartVars.{u} q) : Slots := (a.down.2,a.down.1.val)

def fixed (q : Column) (i : BlockSlots) : Slots := (i.1,q i.2)

private theorem free_inj (q : Column) : Function.Injective (slot.{u} q) := by
  rintro ⟨⟨⟨a,ha⟩,i⟩⟩ ⟨⟨⟨b,hb⟩,j⟩⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (i,a) = (j,b) from h)
  rfl

private theorem fixed_inj (q : Column) : Function.Injective (fixed q) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨rfl,e⟩ := Prod.mk.inj (show (i,q a) = (j,q b) from h)
  rw [q.injective e]

private theorem disjoint (q : Column) (i : BlockSlots) (a : ChartVars.{u} q) :
    fixed q i ≠ slot q a :=
  fun h => a.down.1.property ⟨i.2,congrArg Prod.snd h⟩

private theorem slots_cover (q : Column) (p : Slots) :
    p ∈ Set.range (fixed q) ∨ p ∈ Set.range (slot.{u} q) := by
  rcases p with ⟨i,a⟩
  by_cases h : a ∈ Set.range q
  · obtain ⟨j,rfl⟩ := h
    exact .inl ⟨(i,j),rfl⟩
  · exact .inr ⟨ULift.up (⟨a,h⟩,i),rfl⟩

def rowOrder : Fin 9 ≃ BlockSlots :=
  (finProdFinEquiv (m := 3) (n := 3)).symm.trans (Equiv.prodComm _ _)

variable {k : Type u} [Field k] {K : Type v} [Field K]

private theorem diff_entry (k : Type u) [Field k] (q : Column) (a : ChartVars.{u} q) :
    diff (pderiv a) (universalFrame k q) = Pi.single (slot q a) 1 := by
  classical
  funext p
  rcases slots_cover.{u} q p with ⟨⟨i,j⟩,rfl⟩ | ⟨b,rfl⟩
  · rw [Pi.single_eq_of_ne (disjoint q (i,j) a)]
    change pderiv a (universalFrame k q i (q j)) = 0
    rw [GenusTwelve.Reference.homogeneous_frame q i j]
    split <;> simp
  · have var : universalFrame k q (slot q b).1 (slot q b).2 = X b := by
      rcases b with ⟨⟨⟨b,hb⟩,i⟩⟩
      exact Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 7) q X i hb
    change pderiv a (universalFrame k q (slot q b).1 (slot q b).2) = _
    rw [var]
    by_cases h : b = a
    · subst b
      simp
    · rw [Pi.single_eq_of_ne (mt (@free_inj q b a) h),pderiv_X_of_ne h]

theorem derivative_entry (B : Net k) (q : Column) (a : ChartVars.{u} q) (j : Fin 9) :
    pderiv a (equations B q j) =
      gradient (mapNet C B) (universalFrame k q) (rowOrder j) (slot q a) := by
  let i := (finProdFinEquiv (m := 3) (n := 3)).symm j
  have eq : equations B q j = values (mapNet C B) (universalFrame k q) (rowOrder j) :=
    (values_apply _ _ i.2 i.1).symm
  have h := gradient_differential (pderiv a) (mapNet C B) (universalFrame k q)
    (fun t l m => pderiv_C)
  rw [diff_entry] at h
  rw [eq]
  exact (congrFun h (rowOrder j)).symm.trans (by simp [act,Pi.single_apply,smul_ite])

def rawMinor (B : Net k) (q : Column) (e : Fin 9 ↪ ChartVars.{u} q) : Polys k q :=
  (Matrix.of fun a b : Fin 9 => pderiv (e a) (equations B q b)).det

def freeRows (G : Matrix BlockSlots Slots K) (q : Column) :
    Matrix (ChartVars.{u} q) (Fin 9) K :=
  Matrix.of fun a j => G (rowOrder j) (slot q a)

theorem minor_value (B : Net k) (q : Column) (φ : Polys k q →+* K)
    (e : Fin 9 ↪ ChartVars.{u} q) :
    φ (rawMinor B q e) =
      ((freeRows (gradient (mapNet (φ.comp C) B) ((universalFrame k q).map φ)) q).submatrix e id).det := by
  rw [rawMinor,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change φ (pderiv (e i) (equations B q j)) =
    gradient (mapNet (φ.comp C) B) ((universalFrame k q).map φ) (rowOrder j) (slot q (e i))
  have entry := congrArg (fun T : Matrix BlockSlots Slots K => T (rowOrder j) (slot q (e i)))
    (gradient_map φ (mapNet C B) (universalFrame k q))
  exact (congrArg φ (derivative_entry B q (e i) j)).trans entry

private theorem fixed_read (q : Column) (i : BlockSlots) (p : Slots) :
    read K q i p = if fixed q i = p then 1 else 0 := by
  rcases i with ⟨i,j⟩
  rcases p with ⟨a,b⟩
  simp only [fixed,read,post,sel,Matrix.of_apply,Matrix.submatrix_apply,
    Equiv.refl_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases h : i = a
  · by_cases hb : b = q j
    · simp [h,hb]
    · simp [h,hb,Ne.symm hb]
  · simp [h]

private theorem left_null (G : Matrix BlockSlots Slots K) (q : Column)
    (v : Fin 9 → K) (hv : (show Matrix (ChartVars.{u} q) (Fin 9) K from freeRows G q) *ᵥ v = 0) :
    ∃ t : Constraints → K, (∀ j, t (.inl (rowOrder j)) = v j) ∧
        t ᵥ* stack G (read K q) = 0 := by
  classical
  let x : BlockSlots → K := v ∘ rowOrder.symm
  let a := x ᵥ* G
  let y : BlockSlots → K := fun i => -a (fixed q i)
  refine ⟨Sum.elim x y,fun j => by simp [x],?_⟩
  funext p
  change (∑ i : Constraints, Sum.elim x y i * stack G (read K q) i p) = (0 : K)
  rw [Fintype.sum_sum_type]
  change a p + (∑ i : BlockSlots, y i * read K q i p) = 0
  rcases slots_cover.{u} q p with ⟨i,rfl⟩ | ⟨b,rfl⟩
  · simp [fixed_read,(fixed_inj q).eq_iff,y,mul_ite]
  · have z : a (slot q b) = 0 := by
      change ∑ i : BlockSlots, x i * G i (slot q b) = 0
      rw [← Equiv.sum_comp rowOrder]
      simpa only [x,Function.comp_apply,Equiv.symm_apply_apply,Matrix.mulVec,
        dotProduct,freeRows,Matrix.of_apply,Pi.zero_apply,mul_comm] using congrFun hv b
    simp [fixed_read,disjoint,z]

theorem minor_of_delta (B : Net k) (q : Column) (φ : Polys k q →+* K)
    (V : Matrix Three Slots K)
    (h : delta indexOrder (system (mapNet (φ.comp C) B) ((universalFrame k q).map φ) q) V ≠ 0) :
    ∃ e, φ (rawMinor B q e) ≠ 0 := by
  classical
  letI : Fintype (ChartVars.{u} q) := Fintype.ofFinite _
  let G := gradient (mapNet (φ.comp C) B) ((universalFrame k q).map φ)
  suffices ∃ e : Fin 9 ↪ ChartVars.{u} q, ((freeRows G q).submatrix e id).det ≠ 0 by
    obtain ⟨e,he⟩ := this
    exact ⟨e,by rw [minor_value]; exact he⟩
  apply (minor_iff (show Matrix (ChartVars.{u} q) (Fin 9) K from freeRows G q)).mpr
  intro v hv
  obtain ⟨t,tv,zero⟩ := left_null G q v hv
  let T := stack G (read K q)
  let w : Rows → K := Sum.elim t 0
  have zw : w ᵥ* square indexOrder T V = 0 := by
    funext j
    change ∑ i : Rows, w i * square indexOrder T V i j = (0 : K)
    rw [Fintype.sum_sum_type]
    change (∑ i, t i * T i (indexOrder j)) + ∑ i : Three, (0 : K) * V i (indexOrder j) = 0
    simpa only [zero_mul,Finset.sum_const_zero,add_zero] using
      (show (∑ i, t i * T i (indexOrder j)) = 0 from congrFun zero (indexOrder j))
  have vanish := Matrix.eq_zero_of_vecMul_eq_zero h zw
  exact funext fun j => (tv j).symm.trans (congrFun vanish (.inl (.inl (rowOrder j))))

private theorem zero_on (G : Matrix BlockSlots Slots K) (q : Column)
    (e : Fin 9 ↪ ChartVars.{u} q) (minor : ((freeRows G q).submatrix e id).det ≠ 0)
    (x : Slots → K) (z : G *ᵥ x = 0)
    (off : ∀ i ∉ Set.range (slot q ∘ e), x i = 0) : x = 0 := by
  let L := (freeRows G q).submatrix e id
  have dep : (x ∘ slot q ∘ e) ᵥ* L = 0 := by
    funext j
    have sum := Fintype.sum_of_injective (slot q ∘ e) ((free_inj q).comp e.injective)
      (fun a => x (slot q (e a)) * L a j)
      (fun p => x p * G (rowOrder j) p)
      (fun p h => by rw [off p h,zero_mul]) (fun a => rfl)
    apply sum.trans
    simpa only [Matrix.mulVec,dotProduct,mul_comm,Pi.zero_apply] using congrFun z (rowOrder j)
  have eq := Matrix.eq_zero_of_vecMul_eq_zero minor dep
  funext p
  by_cases hp : p ∈ Set.range (slot q ∘ e)
  · obtain ⟨i,rfl⟩ := hp
    exact congrFun eq i
  · exact off p hp

private theorem completion (G : Matrix BlockSlots Slots K) (q : Column)
    (e : Fin 9 ↪ ChartVars.{u} q) (minor : ((freeRows G q).submatrix e id).det ≠ 0) :
    ∃ b : Three → Slots, delta indexOrder (stack G (read K q)) (tests K b) ≠ 0 := by
  classical
  letI : Fintype (ChartVars.{u} q) := Fintype.ofFinite _
  have dim : Fintype.card (ChartVars.{u} q) = 12 :=
    Nat.card_eq_fintype_card.symm.trans (GenusTwelve.chartVars_card q)
  let c : Three ≃ ↥((Set.range e)ᶜ : Set (ChartVars.{u} q)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set,Fintype.card_range,dim,Fintype.card_fin,Fintype.card_fin])
  let b : Three → Slots := fun i => slot q (c i).val
  refine ⟨b,fun h => ?_⟩
  let F := stack G (read K q)
  let V := tests K b
  obtain ⟨v,nv,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (square indexOrder F V).det = 0 from h)
  let x := v ∘ indexOrder.symm
  have z : stack F V *ᵥ x = 0 := by
    rw [square,Matrix.submatrix_mulVec_equiv] at hv
    exact hv
  have zg : G *ᵥ x = 0 := funext fun i => congrFun z (.inl (.inl i))
  have zr : read K q *ᵥ x = 0 := funext fun i => congrFun z (.inl (.inr i))
  have zt : V *ᵥ x = 0 := funext fun i => congrFun z (.inr i)
  have eq : x = 0 := by
    apply zero_on G q e minor x zg
    intro p hp
    rcases slots_cover.{u} q p with ⟨i,rfl⟩ | ⟨a,rfl⟩
    · simpa [Matrix.mulVec,dotProduct,fixed_read,ite_mul] using congrFun zr i
    · have ne : a ∉ Set.range e := fun ⟨i,hi⟩ => hp ⟨i,congrArg (slot q) hi⟩
      obtain ⟨j,hj⟩ := c.surjective ⟨a,ne⟩
      have ex : b j = slot q a := congrArg (fun u : ↥((Set.range e)ᶜ : Set (ChartVars.{u} q)) => slot q u.val) hj
      rw [← ex]
      simpa [Matrix.mulVec,dotProduct,V,tests,ite_mul] using congrFun zt j
  apply nv
  funext i
  simpa only [x,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using
    congrFun eq (indexOrder i)

theorem delta_of_minor (B : Net k) (q : Column) (φ : Polys k q →+* K)
    (e : Fin 9 ↪ ChartVars.{u} q) (hm : φ (rawMinor B q e) ≠ 0) :
    ∃ b : Three → Slots,
      delta indexOrder (system (mapNet (φ.comp C) B) ((universalFrame k q).map φ) q)
        (tests K b) ≠ 0 := by
  rw [minor_value] at hm
  exact completion _ q e hm

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Pivot
