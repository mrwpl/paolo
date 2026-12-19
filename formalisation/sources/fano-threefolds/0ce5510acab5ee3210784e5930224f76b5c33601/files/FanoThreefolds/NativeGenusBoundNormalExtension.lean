import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.FunctionField.SectionsIntersectionStalks

/-! Extending a generic normal functional from a generating family.
Checking regularity on each of the generators suffices, even on open
sets on which those generators have no distinguished global lifts. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

namespace FanoThreefolds.PanelE.GenusBound.Conic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y T : Scheme.{u}} [IsIntegral T] (f : T ⟶ Y)

/-- Only linearity on the ideal of the generic point is needed. -/
structure GenericNormal where
  δ : Y.presheaf.stalk (f (genericPoint T)) →+ T.functionField
  linear : ∀ a b, (f.stalkMap (genericPoint T)) b = 0 →
    δ (a * b) = (f.stalkMap (genericPoint T)) a * δ b

namespace GenericNormal

variable {f} (D : GenericNormal f)

/-- The ideal of local equations on which the given normal functional
has no pole at the indicated point of the curve. -/
def regularIdeal (x : T) : Ideal (Y.presheaf.stalk (f x)) :=
  let φ := (Y.presheaf.stalkSpecializes ((genericPoint_specializes x).map f.continuous)).hom
  let ψ := (f.stalkMap (genericPoint T)).hom
  let R := algebraMap (T.presheaf.stalk x) T.functionField
  { carrier := {b | ψ (φ b) = 0 ∧ D.δ (φ b) ∈ R.range}
    zero_mem' := by
      change ψ (φ 0) = 0 ∧ D.δ (φ 0) ∈ R.range
      rw [map_zero,map_zero,map_zero]
      exact ⟨rfl,R.range.zero_mem⟩
    add_mem' := by
      rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
      change ψ (φ (a+b)) = 0 ∧ D.δ (φ (a+b)) ∈ R.range
      rw [map_add,map_add,map_add,ha,hb,add_zero]
      exact ⟨rfl,R.range.add_mem ha' hb'⟩
    smul_mem' := by
      rintro a b ⟨hb,hb'⟩
      change ψ (φ (a*b)) = 0 ∧ D.δ (φ (a*b)) ∈ R.range
      rw [map_mul,map_mul,hb,mul_zero,D.linear _ _ hb]
      refine ⟨rfl,R.range.mul_mem ?_ hb'⟩
      exact ⟨(f.stalkMap x) a,(f.stalkSpecializes_stalkMap_apply (genericPoint T) x
        (genericPoint_specializes x) a).symm⟩ }

def RegularAt (x : T) : Prop :=
  AlgebraicGeometry.IdealSheafData.stalk f.ker (f x) ≤ D.regularIdeal x

def Regular : Prop := ∀ x, D.RegularAt x

theorem of_generators (x : T) (U : Y.affineOpens) (hx : f x ∈ U.1)
    {ι : Type*} (a : ι → Γ(Y,U.1)) (span : f.ker.ideal U = Ideal.span (Set.range a))
    (b : ι → Γ(T,f ⁻¹ᵁ U.1))
    (regular : ∀ i, ∀ h : f (genericPoint T) ∈ U.1,
      D.δ (Y.presheaf.germ U.1 (f (genericPoint T)) h (a i)) =
        T.presheaf.germ (f ⁻¹ᵁ U.1) (genericPoint T) h (b i)) : D.RegularAt x := by
  rw [RegularAt,AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ f.ker (f x) U hx,span,
    Ideal.map_le_iff_le_comap,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  let h := (genericPoint_specializes x).map f.continuous
  let ρ := Y.presheaf.stalkSpecializes h
  let g := Y.presheaf.germ U.1 (f x) hx (a i)
  have eg : ρ g = Y.presheaf.germ U.1 (f (genericPoint T)) (h.mem_open U.1.isOpen hx) (a i) :=
    TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  have mem : a i ∈ f.ker.ideal U := by
    rw [span]
    exact Ideal.subset_span (Set.mem_range_self i)
  have zero : f.app U.1 (a i) = 0 := f.ideal_ker_le U mem
  change (f.stalkMap (genericPoint T)) (ρ g) = 0 ∧
    D.δ (ρ g) ∈ (algebraMap (T.presheaf.stalk x) T.functionField).range
  rw [eg,Scheme.Hom.germ_stalkMap_apply,zero,regular]
  haveI : Nonempty (f ⁻¹ᵁ U.1) := ⟨⟨x,hx⟩⟩
  exact ⟨map_zero (T.presheaf.germ (f ⁻¹ᵁ U.1) (genericPoint T) (h.mem_open U.1.isOpen hx)).hom,
    T.presheaf.germ (f ⁻¹ᵁ U.1) x hx (b i),T.algebraMap_germ_eq_germToFunctionField
      (U := f ⁻¹ᵁ U.1) (x := x) hx (b i)⟩

private theorem germ_in_ideal [QuasiCompact f] {U : Y.Opens} (x : T) (hx : f x ∈ U)
    (a : Γ(Y,U)) (ha : f.app U a = 0) :
    Y.presheaf.germ U (f x) hx a ∈ AlgebraicGeometry.IdealSheafData.stalk f.ker (f x) := by
  obtain ⟨V,aff,hit,sub⟩ := exists_isAffineOpen_mem_and_subset hx
  let i := homOfLE (show V ≤ U from sub)
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ f.ker (f x) ⟨V,aff⟩ hit,
    ← Y.presheaf.germ_res_apply i (f x) hit a]
  apply Ideal.mem_map_of_mem
  rw [Scheme.Hom.ker_apply]
  change f.app V (Y.presheaf.map i.op a) = 0
  apply germ_injective_of_isIntegral T x (show x ∈ f ⁻¹ᵁ V from hit)
  rw [← Scheme.Hom.germ_stalkMap_apply,Y.presheaf.germ_res_apply,
    Scheme.Hom.germ_stalkMap_apply,ha]
  exact (map_zero (T.presheaf.germ (f ⁻¹ᵁ U) x hx).hom).trans
    (map_zero (T.presheaf.germ (f ⁻¹ᵁ V) x hit).hom).symm

variable [QuasiCompact f]

theorem extends_to_sections (reg : D.Regular) (U : Y.Opens)
    (a : Γ(Y,U)) (ha : f.app U a = 0) :
    ∃ b : Γ(T,f ⁻¹ᵁ U), ∀ h : f (genericPoint T) ∈ U,
      T.presheaf.germ (f ⁻¹ᵁ U) (genericPoint T) h b =
        D.δ (Y.presheaf.germ U (f (genericPoint T)) h a) := by
  by_cases h : f (genericPoint T) ∈ U
  · haveI : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint T,h⟩⟩
    let z := D.δ (Y.presheaf.germ U (f (genericPoint T)) h a)
    suffices w : ∀ x : f ⁻¹ᵁ U, ∃ b : T.presheaf.stalk x.val,
        algebraMap (T.presheaf.stalk x.val) T.functionField b = z by
      obtain ⟨b,hb⟩ := exists_germToFunctionField_eq_of_forall_mem_range T (f ⁻¹ᵁ U) z w
      exact ⟨b,fun _ => hb⟩
    intro x
    have good := (reg x.val (germ_in_ideal x.val x.property a ha)).2
    let spec := (genericPoint_specializes x.val).map f.continuous
    change D.δ (Y.presheaf.stalkSpecializes spec (Y.presheaf.germ U (f x.val) x.property a)) ∈
      (algebraMap (T.presheaf.stalk x.val) T.functionField).range at good
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply] at good
    exact good
  · exact ⟨0,fun e => (h e).elim⟩

def value (reg : D.Regular) {U : Y.Opens} (a : Γ(Y,U)) (ha : f.app U a = 0) :
    Γ(T,f ⁻¹ᵁ U) := (D.extends_to_sections reg U a ha).choose

theorem germ_value (reg : D.Regular) {U : Y.Opens} (a : Γ(Y,U)) (ha : f.app U a = 0)
    (h : f (genericPoint T) ∈ U) :
    T.presheaf.germ (f ⁻¹ᵁ U) (genericPoint T) h (D.value reg a ha) =
      D.δ (Y.presheaf.germ U (f (genericPoint T)) h a) :=
  (D.extends_to_sections reg U a ha).choose_spec h

private theorem section_ext {U : T.Opens} (a b : Γ(T,U))
    (h : ∀ h : genericPoint T ∈ U, T.presheaf.germ U (genericPoint T) h a =
      T.presheaf.germ U (genericPoint T) h b) : a = b := by
  by_cases e : U = ⊥
  · subst U
    exact Subsingleton.elim _ _
  · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr
      (show (U : Set T) ≠ ∅ from fun h => e (SetLike.coe_injective h))
    have hit := (genericPoint_specializes x).mem_open U.isOpen hx
    exact germ_injective_of_isIntegral T _ hit (h hit)

theorem value_add (reg : D.Regular) {U : Y.Opens} {a b c : Γ(Y,U)}
    (ha : f.app U a = 0) (hb : f.app U b = 0) (hc : f.app U c = 0) (e : c = a+b) :
    D.value reg c hc = D.value reg a ha + D.value reg b hb := by
  refine section_ext _ _ fun h => ?_
  let g := Y.presheaf.germ U (f (genericPoint T)) h
  let q := T.presheaf.germ (f ⁻¹ᵁ U) (genericPoint T) h
  calc
    _ = D.δ (g c) := D.germ_value reg c hc h
    _ = D.δ (g a + g b) := congrArg D.δ ((congrArg g e).trans (map_add g.hom a b))
    _ = D.δ (g a) + D.δ (g b) := map_add D.δ _ _
    _ = q (D.value reg a ha) + q (D.value reg b hb) := congrArg₂ (· + ·)
      (D.germ_value reg a ha h).symm (D.germ_value reg b hb h).symm
    _ = _ := (map_add q.hom _ _).symm

theorem value_mul (reg : D.Regular) {U : Y.Opens} (a : Γ(Y,U)) {b c : Γ(Y,U)}
    (hb : f.app U b = 0) (hc : f.app U c = 0) (e : c = a*b) :
    D.value reg c hc = f.app U a * D.value reg b hb := by
  refine section_ext _ _ fun h => ?_
  let g := Y.presheaf.germ U (f (genericPoint T)) h
  let q := T.presheaf.germ (f ⁻¹ᵁ U) (genericPoint T) h
  have zero : f.stalkMap (genericPoint T) (g b) = 0 :=
    (f.germ_stalkMap_apply U (genericPoint T) h b).trans
      ((congrArg q hb).trans (map_zero q.hom))
  calc
    _ = D.δ (g c) := D.germ_value reg c hc h
    _ = D.δ (g a * g b) := congrArg D.δ ((congrArg g e).trans (map_mul g.hom a b))
    _ = f.stalkMap (genericPoint T) (g a) * D.δ (g b) := D.linear _ _ zero
    _ = q (f.app U a) * q (D.value reg b hb) := congrArg₂ (· * ·)
      (f.germ_stalkMap_apply U (genericPoint T) h a) (D.germ_value reg b hb h).symm
    _ = _ := (map_mul q.hom _ _).symm

theorem value_res (reg : D.Regular) {U V : Y.Opens} (i : V ⟶ U)
    {a : Γ(Y,U)} {b : Γ(Y,V)} (ha : f.app U a = 0) (hb : f.app V b = 0)
    (e : b = Y.presheaf.map i.op a) :
    D.value reg b hb = T.presheaf.map (homOfLE (f.preimage_mono i.le)).op (D.value reg a ha) := by
  refine section_ext _ _ fun h => ?_
  rw [D.germ_value reg b hb h,T.presheaf.germ_res_apply]
  exact (congrArg D.δ ((congrArg (Y.presheaf.germ V (f (genericPoint T)) h) e).trans
    (Y.presheaf.germ_res_apply i (f (genericPoint T)) h a))).trans
    (D.germ_value reg a ha (i.le h)).symm

end GenericNormal
end
end FanoThreefolds.PanelE.GenusBound.Conic
