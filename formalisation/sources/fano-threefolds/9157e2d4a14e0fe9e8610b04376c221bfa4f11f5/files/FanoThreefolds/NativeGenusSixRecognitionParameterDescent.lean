import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.CohenMacaulay.Defs
import StacksFrontier.RingTheory.Depth.Dimension
import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters

/-! Regularity on the ambient local ring and an intersection identity
for the whole parameter ideal suffice to descend the parameters to a
quotient. The proof removes the last parameter by Nakayama's lemma. -/

open IsLocalRing RingTheory.Sequence

universe u v
namespace FanoThreefolds.PanelE.GenusSixRecognition.ConeVertex

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  {B : Type v} [CommRing B]

private theorem remove_parameter (I J : Ideal A) (x : A)
    (hx : x ∈ maximalIdeal A) (cancel : ∀ y, x*y ∈ J → y ∈ J)
    (full : I ⊓ (J ⊔ Ideal.span {x}) = (J ⊔ Ideal.span {x}) * I) :
    I ⊓ J = J * I ∧ ∀ y, x*y ∈ J ⊔ I → y ∈ J ⊔ I := by
  have decompose (p : A) (hi : p ∈ I) (hj : p ∈ J ⊔ Ideal.span {x}) :
      ∃ t ∈ I, p - x*t ∈ J * I := by
    have mem : p ∈ (J ⊔ Ideal.span {x}) * I := full.le ⟨hi,hj⟩
    rw [Ideal.sup_mul] at mem
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp mem
    obtain ⟨t,ht,eq⟩ := Ideal.mem_span_singleton_mul.mp hb
    exact ⟨t,ht,by rwa [eq,← e,add_sub_cancel_right]⟩
  have incJ : J ≤ J ⊔ Ideal.span {x} := le_sup_left
  have incx : Ideal.span {x} ≤ J ⊔ Ideal.span {x} := le_sup_right
  constructor
  · refine le_antisymm ?_ (le_inf Ideal.mul_le_right Ideal.mul_le_left)
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {x})
      (IsNoetherian.noetherian _) ?_ ?_
    · exact ((Ideal.span_singleton_le_iff_mem _).mpr hx).trans (maximalIdeal_le_jacobson _)
    · rw [Ideal.smul_eq_mul]
      intro p hp
      obtain ⟨t,ht,mem⟩ := decompose p hp.1 (incJ hp.2)
      have xt : x*t ∈ J := by
        have h := J.sub_mem hp.2 (Ideal.mul_le_left mem)
        rwa [sub_sub_cancel] at h
      exact Submodule.mem_sup.mpr ⟨_,mem,x*t,
        Ideal.mem_span_singleton_mul.mpr ⟨t,⟨ht,cancel t xt⟩,rfl⟩,sub_add_cancel _ _⟩
  · intro y hy
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hy
    have mem : b ∈ J ⊔ Ideal.span {x} := by
      have m : x*y ∈ J ⊔ Ideal.span {x} :=
        incx (Ideal.mem_span_singleton.mpr (dvd_mul_right x y))
      rw [← e] at m
      exact ((J ⊔ Ideal.span {x}).add_mem_iff_right (incJ ha)).mp m
    obtain ⟨t,ht,bt⟩ := decompose b hb mem
    have diff : x*(y-t) ∈ J := by
      rw [mul_sub,← e,add_sub_assoc]
      exact J.add_mem ha (Ideal.mul_le_left bt)
    exact Submodule.mem_sup.mpr ⟨y-t,cancel _ diff,t,ht,sub_add_cancel _ _⟩

private theorem quotient_regular (f : A →+* B) (hf : Function.Surjective f) :
    ∀ l : List A, IsWeaklyRegular A l → (∀ x ∈ l, x ∈ maximalIdeal A) →
      RingHom.ker f ⊓ Ideal.ofList l = Ideal.ofList l * RingHom.ker f →
      IsWeaklyRegular B (l.map f) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton init x ih =>
    intro hw hm eq
    rw [isWeaklyRegular_append_iff,isWeaklyRegular_singleton_iff,
      Ideal.smul_eq_mul,Ideal.mul_top] at hw
    rw [Ideal.ofList_append,Ideal.ofList_singleton] at eq
    have cancel : ∀ a : A, x*a ∈ Ideal.ofList init → a ∈ Ideal.ofList init :=
      (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.ofList init) x).mp hw.2
    obtain ⟨prev,last⟩ := remove_parameter (RingHom.ker f) (Ideal.ofList init) x
      (hm x (by simp)) cancel eq
    rw [List.map_append,List.map_singleton,isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff,Ideal.smul_eq_mul,Ideal.mul_top,← Ideal.map_ofList]
    refine ⟨ih hw.1 (fun t ht => hm t (List.mem_append.mpr (Or.inl ht))) prev,?_⟩
    have back : ((Ideal.ofList init).map f).comap f = Ideal.ofList init ⊔ RingHom.ker f :=
      Ideal.comap_map_of_surjective f hf _
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    intro b hb
    obtain ⟨a,rfl⟩ := hf b
    change f x * f a ∈ (Ideal.ofList init).map f at hb
    rw [← map_mul] at hb
    exact back.ge (last a (back.le hb))

variable [IsLocalRing B] [IsNoetherianRing B]

private theorem parameter_dimension (l : List B) (reg : IsWeaklyRegular B l)
    (rad : (Ideal.ofList l).radical = maximalIdeal B) :
    Module.IsMaximalCohenMacaulay B B ∧ ringKrullDim B = (l.length : WithBot ℕ∞) := by
  classical
  let J := Ideal.ofList l
  have sub : J ≤ maximalIdeal B := Ideal.le_radical.trans rad.le
  have mem : ∀ x ∈ l, x ∈ maximalIdeal B := fun _ h => sub (Ideal.subset_span h)
  have good : RingTheory.Sequence.IsRegular B l :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal mem).mpr reg
  have lo : (l.length : WithBot ℕ∞) ≤
      (Module.depth B (maximalIdeal B) B : WithBot ℕ∞) := by
    exact_mod_cast Module.le_depth_of_isRegular (maximalIdeal B) mem good
  have size : J.spanFinrank ≤ l.length := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite l.finite_toSet).trans ?_
    rw [← List.coe_toFinset,Set.ncard_coe_finset]
    exact l.toFinset_card_le
  have notTop : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top sub
  have hi : ringKrullDim B ≤ (l.length : WithBot ℕ∞) := by
    calc
      _ = ((maximalIdeal B).height : WithBot ℕ∞) := maximalIdeal_height_eq_ringKrullDim.symm
      _ = (J.height : WithBot ℕ∞) := by
        rw [← rad,Stacks.KrullDimension.SystemOfParameters.radical_height]
      _ ≤ ((J.spanFinrank : ℕ∞) : WithBot ℕ∞) := by
        exact_mod_cast Ideal.height_le_spanFinrank J notTop
      _ ≤ _ := by exact_mod_cast size
  have bound := Module.depth_le_ringKrullDim B
  exact ⟨le_antisymm bound (hi.trans lo),le_antisymm hi (lo.trans bound)⟩

/-- Descend a sequence through a quotient of a Noetherian local ring.
The radical condition makes its image a system of parameters. -/
theorem descent (f : A →+* B) (hf : Function.Surjective f) (l : List A)
    (reg : IsWeaklyRegular A l)
    (meet : RingHom.ker f ⊓ Ideal.ofList l = Ideal.ofList l * RingHom.ker f)
    (rad : (RingHom.ker f ⊔ Ideal.ofList l).radical = maximalIdeal A) :
    Module.IsMaximalCohenMacaulay B B ∧ ringKrullDim B = (l.length : WithBot ℕ∞) := by
  have sub : RingHom.ker f ⊔ Ideal.ofList l ≤ maximalIdeal A :=
    Ideal.le_radical.trans rad.le
  have into : Ideal.ofList l ≤ maximalIdeal A := le_sup_right.trans sub
  have mem : ∀ x ∈ l, x ∈ maximalIdeal A := fun _ h => into (Ideal.subset_span h)
  have hr : (Ideal.ofList (l.map f)).radical = maximalIdeal B := by
    have hk : RingHom.ker f ≤ RingHom.ker f ⊔ Ideal.ofList l := le_sup_left
    have im : (RingHom.ker f ⊔ Ideal.ofList l).map f = (Ideal.ofList l).map f := by
      rw [Ideal.map_sup,RingHom.map_ker,bot_sup_eq]
    rw [← Ideal.map_ofList,← im,← Ideal.map_radical_of_surjective hf hk,rad]
    exact IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le hf
      (hk.trans sub))
  simpa only [List.length_map] using
    parameter_dimension (l.map f) (quotient_regular f hf l reg mem meet) hr

end FanoThreefolds.PanelE.GenusSixRecognition.ConeVertex
