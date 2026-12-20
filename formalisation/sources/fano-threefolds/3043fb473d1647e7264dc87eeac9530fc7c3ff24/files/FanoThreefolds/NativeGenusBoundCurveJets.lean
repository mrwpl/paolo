import FanoThreefolds.NativeGenusBoundFirstProductBound
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Module

/-! First jets of a critical system and their restriction to a curve.
The mixed products below use only the dimension of the restricted
linear system and the integrality of the curve. -/

open Module

universe u v w z
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W] (μ : V →ₗ[k] V →ₗ[k] W)
    {B : Type z} [CommRing B] [Algebra k B]

def mixedSpace (U P : Submodule k V) : Submodule k W :=
  Submodule.span k (Set.range (fun q : U × P => μ q.1 q.2))

theorem mixed_mem {U P : Submodule k V} {x y : V} (hx : x ∈ U) (hy : y ∈ P) :
    μ x y ∈ mixedSpace μ U P :=
  Submodule.subset_span ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩

variable [FiniteDimensional k V] [FiniteDimensional k W]

/-- On the image the space of products with zero first jet consists
precisely of sums of products with both factors zero at the point. -/
theorem critical_jet_kernel [IsDomain B] [Algebra.FiniteType k B]
    (crit : Critical μ) (r : V →ₗ[k] B) (T : W →ₗ[k] B)
    (prod : ∀ x y, T (μ x y) = r x * r y) (u : V) (one : r u = 1)
    (gen : Algebra.adjoin k (Set.range r) = ⊤) (big : 3 ≤ ringKrullDim B)
    (m : Ideal B) [m.IsMaximal] (e : (B ⧸ m) ≃ₐ[k] k) :
    let P := (m.restrictScalars k).comap r
    finrank k P + 1 = finrank k V ∧ finrank k (pairSpace μ P) + 4 = finrank k W ∧
      ∀ w, T w ∈ m^2 ↔ w ∈ pairSpace μ P := by
  intro P
  let ℓ := e.toLinearMap.comp ((Ideal.Quotient.mkₐ k m).toLinearMap.comp r)
  have ker : P = LinearMap.ker ℓ := by
    ext x
    change r x ∈ m ↔ e (Ideal.Quotient.mk m (r x)) = 0
    rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  have unit : ℓ u = 1 := by
    change e (Ideal.Quotient.mk m (r u)) = 1
    rw [one,map_one,map_one]
  have onto : Function.Surjective ℓ := fun a => ⟨a • u,by rw [map_smul,unit,smul_eq_mul,mul_one]⟩
  have codim : finrank k P + 1 = finrank k V := by
    have h := ℓ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,← ker,add_comm] at h
    exact h
  let S := pairSpace μ P
  let p := (Ideal.Quotient.mkₐ k (m^2)).toLinearMap
  let h := p.comp T
  have sur : Function.Surjective h := by
    intro y
    obtain ⟨x,hx⟩ := jet_surjective r u one gen m e y
    refine ⟨μ u x,?_⟩
    change p (T (μ u x)) = y
    rw [prod,one,one_mul]
    exact hx
  have sub : S ≤ LinearMap.ker h := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change Ideal.Quotient.mk (m^2) (T (μ x y)) = 0
    rw [prod,Ideal.Quotient.eq_zero_iff_mem,pow_two]
    exact Ideal.mul_mem_mul (show r x ∈ m from x.property) (show r y ∈ m from y.property)
  have rank := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at rank
  have mono := Submodule.finrank_mono sub
  have four := (jet_size big m e).1
  obtain ⟨large,small,lower⟩ := crit
  have low : 5 * finrank k P ≤ finrank k S + 12 := lower P (by omega) (by omega)
  have same := Submodule.eq_of_le_of_finrank_le sub (by omega)
  refine ⟨codim,show finrank k S + 4 = _ by omega,fun w => ?_⟩
  change T w ∈ m^2 ↔ w ∈ S
  rw [same]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

private theorem two_extra (U P : Submodule k V) (le : U ≤ P)
    (size : finrank k P ≤ finrank k U + 2) :
    ∃ x ∈ P, ∃ y ∈ P, P ≤ U ⊔ Submodule.span k ({x,y} : Set V) := by
  classical
  by_cases hx : ∃ x ∈ P, x ∉ U
  · obtain ⟨x,px,ux⟩ := hx
    let A := U ⊔ Submodule.span k {x}
    have xa : x ∈ A := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
    have aP : A ≤ P := sup_le le ((Submodule.span_singleton_le_iff_mem x P).mpr px)
    by_cases hy : ∃ y ∈ P, y ∉ A
    · obtain ⟨y,py,ay⟩ := hy
      let B := U ⊔ Submodule.span k ({x,y} : Set V)
      have ab : A ≤ B := sup_le le_sup_left (le_trans
        (Submodule.span_mono (by simp : ({x} : Set V) ⊆ {x,y})) le_sup_right)
      have yb : y ∈ B := Submodule.mem_sup_right (Submodule.subset_span (by simp))
      have bp : B ≤ P := sup_le le (Submodule.span_le.mpr (by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl|h
        · exact px
        · rw [Set.mem_singleton_iff.mp h]
          exact py))
      have fa := Submodule.finrank_lt_finrank_of_lt
        (show U < A from lt_of_le_not_ge le_sup_left (fun h => ux (h xa)))
      have fb := Submodule.finrank_lt_finrank_of_lt
        (show A < B from lt_of_le_not_ge ab (fun h => ay (h yb)))
      exact ⟨x,px,y,py,(Submodule.eq_of_le_of_finrank_le bp (by omega)).ge⟩
    · refine ⟨x,px,x,px,?_⟩
      have pa : P ≤ A := fun y h => Classical.byContradiction fun h' => hy ⟨y,h,h'⟩
      simpa only [Set.pair_eq_singleton,A] using pa
  · refine ⟨0,P.zero_mem,0,P.zero_mem,?_⟩
    have pu : P ≤ U := fun x h => Classical.byContradiction fun h' => hx ⟨x,h,h'⟩
    exact pu.trans le_sup_left

variable [IsAlgClosed k] [CharZero k]

private theorem binary_product (swap : ∀ a b, μ a b = μ b a)
    (P : Submodule k V) (x y : V) (px : x ∈ P) (py : y ∈ P)
    (a b c : k) : ∃ p ∈ P, ∃ q ∈ P, μ p q = a • μ x x + b • μ x y + c • μ y y := by
  by_cases ha : a = 0
  · refine ⟨b • x + c • y,P.add_mem (P.smul_mem _ px) (P.smul_mem _ py),y,py,?_⟩
    simp only [ha,zero_smul,zero_add,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply]
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim a b c) zero_lt_two
  obtain ⟨t,ht⟩ := exists_quadratic_eq_zero ha (b:=b) (c:=c) ⟨s,hs.symm.trans (pow_two s)⟩
  refine ⟨x - t • y,P.sub_mem px (P.smul_mem _ py),a • x + (b+a*t) • y,
    P.add_mem (P.smul_mem _ px) (P.smul_mem _ py),?_⟩
  rw [show c = -(a*(t*t)+b*t) from eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ht)]
  simp only [map_add,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,swap y x]
  module

/-- The restrictions of the point hyperplanes modulo the curve
hyperplanes have dimension at most two. Modulo the mixed products
each sum of products through the point is a single product. -/
theorem one_product_mod_mixed (swap : ∀ a b, μ a b = μ b a)
    (U P : Submodule k V) (le : U ≤ P) (size : finrank k P ≤ finrank k U + 2)
    (w : W) (hw : w ∈ pairSpace μ P) :
    ∃ p ∈ P, ∃ q ∈ P, w - μ p q ∈ mixedSpace μ U P := by
  obtain ⟨x,px,y,py,span⟩ := two_extra U P le size
  let M := mixedSpace μ U P
  let N := Submodule.span k ({μ x x,μ x y,μ y y} : Set W)
  have split : pairSpace μ P ≤ M ⊔ N := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a,b⟩,rfl⟩
    obtain ⟨u,hu,v,hv,ha⟩ := Submodule.mem_sup.mp (span a.property)
    obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hv
    obtain ⟨u',hu',v',hv',hb⟩ := Submodule.mem_sup.mp (span b.property)
    obtain ⟨s',t',rfl⟩ := Submodule.mem_span_pair.mp hv'
    have hp : s • x + t • y ∈ P := P.add_mem (P.smul_mem _ px) (P.smul_mem _ py)
    change μ a b ∈ M ⊔ N
    rw [← ha,map_add,LinearMap.add_apply]
    refine (M ⊔ N).add_mem (Submodule.mem_sup_left (mixed_mem μ hu b.property)) ?_
    rw [← hb,map_add,swap _ u']
    refine (M ⊔ N).add_mem (Submodule.mem_sup_left (mixed_mem μ hu' hp))
      (Submodule.mem_sup_right ?_)
    refine Submodule.mem_span_triple.mpr ⟨s*s',s*t'+t*s',t*t',?_⟩
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,swap y x]
    module
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (split hw)
  obtain ⟨a,b,c,rfl⟩ := Submodule.mem_span_triple.mp hv
  obtain ⟨p,hp,q,hq,h⟩ := binary_product μ swap P x y px py a b c
  refine ⟨p,hp,q,hq,?_⟩
  rw [h,add_sub_cancel_right]
  exact hu

/-- Among quadrics singular at a given point and vanishing on a
line or conic through it, one factor can always be taken to vanish
on the whole curve. The other vanishes at the marked point. -/
theorem mixed_at_point [IsDomain B] [Algebra.FiniteType k B]
    (crit : Critical μ) (swap : ∀ a b, μ a b = μ b a)
    (r : V →ₗ[k] B) (T : W →ₗ[k] B)
    (prod : ∀ x y, T (μ x y) = r x * r y) (u : V) (one : r u = 1)
    (gen : Algebra.adjoin k (Set.range r) = ⊤) (big : 3 ≤ ringKrullDim B)
    (m : Ideal B) [m.IsMaximal] (e : (B ⧸ m) ≃ₐ[k] k)
    (I : Ideal B) [hI : I.IsPrime] (inside : I ≤ m)
    (small : finrank k V ≤ finrank k ((I.restrictScalars k).comap r) + 3) :
    let U := (I.restrictScalars k).comap r
    let P := (m.restrictScalars k).comap r
    ∀ w, T w ∈ I → T w ∈ m^2 → w ∈ mixedSpace μ U P := by
  intro U P w hw hjet
  have up : U ≤ P := fun _ h => inside h
  have van : mixedSpace μ U P ≤ (I.restrictScalars k).comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change T (μ x y) ∈ I
    rw [prod]
    exact I.mul_mem_right _ x.property
  obtain ⟨codim,_,jets⟩ := critical_jet_kernel μ crit r T prod u one gen big m e
  have size : finrank k P ≤ finrank k U + 2 := by
    change finrank k P + 1 = finrank k V at codim
    change finrank k V ≤ finrank k U + 3 at small
    omega
  obtain ⟨p,hp,q,hq,rest⟩ := one_product_mod_mixed μ swap U P up size w ((jets w).mp hjet)
  have sub : T (w - μ p q) ∈ I := van rest
  rw [map_sub] at sub
  have pq : T (μ p q) ∈ I := by
    have h := I.sub_mem hw sub
    rw [sub_sub_cancel] at h
    exact h
  rw [prod] at pq
  have h : μ p q ∈ mixedSpace μ U P := by
    rcases hI.mem_or_mem pq with h|h
    · exact mixed_mem μ (show p ∈ U from h) hq
    · rw [swap]
      exact mixed_mem μ (show q ∈ U from h) hp
  have sum := (mixedSpace μ U P).add_mem rest h
  rw [sub_add_cancel] at sum
  exact sum

end
end FanoThreefolds.PanelE.GenusBound.Ratio
