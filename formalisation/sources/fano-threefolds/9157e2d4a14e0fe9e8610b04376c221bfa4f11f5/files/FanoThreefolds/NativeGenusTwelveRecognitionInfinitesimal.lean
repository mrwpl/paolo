import FanoThreefolds.NativeGenusTwelveRecognitionLinearComparison

/-! Tangents of the literal ordered system. A dual-number graph whose
contractions vanish gives a linear functional on the actual sections,
because the 196-dimensional space of relations is exact. -/

open AlgebraicGeometry Module
universe u v w
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
open Readings Exterior
open GenusTwelve (Column)
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {V : Submodule k R} {ρ : R →ₐ[k] k} {f : Frame ρ}
  {L : Fin 3 → Fin 4 → PlaneRing k} {w : R} {x : Fin 3 → Fin 4 → R}
  {a : Fin 3 → Fin 6 → R} {z : Fin 4 → R}

namespace Infinitesimal
noncomputable section

abbrev DualNumber (k : Type u) [Field k] := TrivSqZeroExt k k

def direction (y : Mixed k) (i : Fin 3) (j : Fin 4) : DualNumber k :=
  TrivSqZeroExt.inr (y i j)

private theorem direction_mul (y : Mixed k) (i j : Fin 3) (a b : Fin 4) :
    direction y i a * direction y j b = 0 :=
  TrivSqZeroExt.inr_mul_inr k (y i a) (y j b)

theorem direction_cof (y : Mixed k) (i : Fin 3) : cof (direction y) i = 0 := by
  funext j
  simp only [cof,wedge,direction_mul,sub_self]
  fin_cases j <;> simp

def first (y : Mixed k) : Ordered.Ambient k →ₗ[k] k :=
  (TrivSqZeroExt.sndHom k k).comp (Ordered.evaluate k (Net.graph 1 (direction y)))

theorem linear_factor {A : Type w} [AddCommGroup A] [Module k A]
    {B : Type v} [AddCommGroup B] [Module k B]
    (F : A →ₗ[k] B) (G : A →ₗ[k] k) (sub : LinearMap.ker F ≤ LinearMap.ker G) :
    ∃ ℓ : B →ₗ[k] k, ∀ b, ℓ (F b) = G b := by
  obtain ⟨r,hr⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨ℓ,hℓ⟩ := (G.comp r).exists_extend
  refine ⟨ℓ,fun b => ?_⟩
  have inv : F (r (F.rangeRestrict b)) = F b :=
    congrArg Subtype.val (LinearMap.congr_fun hr (F.rangeRestrict b))
  have mem : r (F.rangeRestrict b)-b ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker,map_sub,inv,sub_self]
  have zero := LinearMap.mem_ker.mp (sub mem)
  rw [map_sub] at zero
  exact (LinearMap.congr_fun hℓ (F.rangeRestrict b)).trans (sub_eq_zero.mp zero)

theorem kernel_inclusion (B : GenusTwelve.Net k) (y : Mixed k)
    (test : ∀ t c, GenusTwelve.contractedMinor ((B t).map (algebraMap k (DualNumber k)))
      (Net.graph 1 (direction y)) c = 0) : linearRelations B ≤ LinearMap.ker (first y) := by
  let M := Net.graph 1 (direction y)
  have inc : linearRelations B ≤ LinearMap.ker (Ordered.evaluate k M) := by
    rw [Ordered.relations_eq]
    refine sup_le (Ordered.evaluate_swaps _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨t,c⟩,rfl⟩
    change Ordered.equation B (t,c) ∈ LinearMap.ker (Ordered.evaluate k M)
    rw [LinearMap.mem_ker,Ordered.equation,Ordered.evaluate_contraction]
    exact test t c
  exact inc.trans (LinearMap.ker_le_ker_comp (Ordered.evaluate k M) (TrivSqZeroExt.sndHom k k))

theorem transfer_volume (w : R) (x : Fin 3 → Fin 4 → R) (y : Mixed k)
    (ℓ : R →ₗ[k] k) (h : ∀ F, ℓ (Ordered.evaluate k (Net.graph w x) F) = first y F)
    (i j l : Fin 7) :
    ℓ (volume (columns w x i) (columns w x j) (columns w x l)) =
      TrivSqZeroExt.snd (volume (columns 1 (direction y) i)
        (columns 1 (direction y) j) (columns 1 (direction y) l)) := by
  by_cases ij : i = j
  · rw [ij,repeated,repeated,map_zero,TrivSqZeroExt.snd_zero]
  by_cases jl : j = l
  · rw [jl,rotate,rotate (columns 1 (direction y) i),repeated,repeated,
      map_zero,TrivSqZeroExt.snd_zero]
  by_cases il : i = l
  · rw [il,reverse_first,reverse_first (columns 1 (direction y) l),rotate,rotate
      (columns 1 (direction y) j),repeated,repeated,neg_zero,neg_zero,
      map_zero,TrivSqZeroExt.snd_zero]
  let q : Column := ⟨![i,j,l],by
    intro b c e
    fin_cases b <;> fin_cases c <;> simp [ij,jl,il,Ne.symm ij,Ne.symm jl,Ne.symm il] at e ⊢⟩
  have e := h (orderedVariable k q)
  change ℓ (Ordered.evaluate k (Net.graph w x) (orderedVariable k q)) =
    TrivSqZeroExt.snd (Ordered.evaluate k (Net.graph 1 (direction y)) (orderedVariable k q)) at e
  rw [Ordered.evaluate_var,Ordered.evaluate_var,← GenusTwelve.minorAt_column,
    ← GenusTwelve.minorAt_column,literal,literal] at e
  exact e

theorem transfer_lower (w : R) (x : Fin 3 → Fin 4 → R) (y : Mixed k)
    (ℓ : R →ₗ[k] k) (h : ∀ F, ℓ (Ordered.evaluate k (Net.graph w x) F) = first y F)
    (i j l : Fin 4) :
    ℓ (volume (atD x i) (atD x j) (atD x l)) = 0 := by
  have t := transfer_volume w x y ℓ h (Fin.natAdd 3 i) (Fin.natAdd 3 j) (Fin.natAdd 3 l)
  have vanish : area (atD (direction y) i) (atD (direction y) j) = 0 := by
    funext a
    simp only [area,atD,direction_mul,sub_self,Pi.zero_apply]
  simp only [columns_right] at t
  exact t.trans (by simp only [volume,vanish,dot,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    TrivSqZeroExt.snd_zero])

theorem transfer_minors (w : R) (x : Fin 3 → Fin 4 → R) (y : Mixed k)
    (ℓ : R →ₗ[k] k) (h : ∀ F, ℓ (Ordered.evaluate k (Net.graph w x) F) = first y F)
    (j : Fin 4) : ℓ (minors x j) = 0 := by
  have t := transfer_lower w x y ℓ h
  fin_cases j
  · have eq : minors x 0 = volume (atD x 1) (atD x 2) (atD x 3) := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,dual0,cof,wedge,nextRow,lastRow] <;> ring
    exact (congrArg ℓ eq).trans (t 1 2 3)
  · have eq : minors x 1 = -volume (atD x 0) (atD x 2) (atD x 3) := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,dual1,cof,wedge,nextRow,lastRow] <;> ring
    exact (congrArg ℓ eq).trans (by rw [map_neg,t,neg_zero])
  · have eq : minors x 2 = volume (atD x 0) (atD x 1) (atD x 3) := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,cof,wedge,nextRow,lastRow] <;> ring
    exact (congrArg ℓ eq).trans (t 0 1 3)
  · have eq : minors x 3 = -volume (atD x 0) (atD x 1) (atD x 2) := by
      simp [volume,dot,area,atD,Fin.sum_univ_three,minors,cof,wedge,nextRow,lastRow] <;> ring
    exact (congrArg ℓ eq).trans (by rw [map_neg,t,neg_zero])

end
end Infinitesimal

namespace Recovered
open Infinitesimal
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    (h : Recovered f V L w x a z)
include h

theorem graph_kernel (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L)
    (B : GenusTwelve.Net k) (good : GenusTwelve.Admissible B)
    (van : ∀ t c, GenusTwelve.contractedMinor ((B t).map (algebraMap k R))
      (Net.graph w x) c = 0) :
    LinearMap.ker (Ordered.evaluate k (Net.graph w x)) = linearRelations B := by
  let F := Ordered.evaluate k (Net.graph w x)
  letI : Module.Finite k (Ordered.Ambient k) := Module.Finite.of_basis
    (PanelB.LinearSection.variableBasis k GenusTwelve.orderedDimension)
  have size := F.finrank_range_add_finrank_ker
  have full : LinearMap.range F = scaled V w := by
    rw [← h.ordered_span o lin,← Submodule.map_top,← Ordered.ordered_span k,
      Submodule.map_span,← Set.range_comp]
    have eq : F ∘ orderedVariable k = fun q => Grassmannian.plucker (Net.graph w x) q :=
      funext (Ordered.evaluate_var _)
    rw [eq]
    rfl
  have inj : Function.Injective (LinearMap.mulLeft k (w^2)) :=
    fun _ _ e => mul_left_cancel₀ (pow_ne_zero _ h.nonzero) e
  have rank : finrank k (scaled V w) = 14 :=
    (Submodule.equivMapOfInjective (LinearMap.mulLeft k (w^2)) inj V).finrank_eq.symm.trans o.dim
  have low : 196 ≤ finrank k (linearRelations B) := Ordered.relations_lower B good
  rw [full,rank,Ordered.ambient_rank] at size
  have inc : linearRelations B ≤ LinearMap.ker F := by
    rw [Ordered.relations_eq]
    refine sup_le (Ordered.evaluate_swaps _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨⟨t,c⟩,rfl⟩
    change Ordered.evaluate k (Net.graph w x) (GenusTwelve.contraction (B t) c) = 0
    rw [Ordered.evaluate_contraction]
    exact van t c
  have kerRank : finrank k (LinearMap.ker F) = 196 :=
    Nat.add_left_cancel (show 14 + finrank k (LinearMap.ker F) = 14 + 196 from size)
  exact (Submodule.eq_of_le_of_finrank_le inc (kerRank.le.trans low)).symm

theorem transfer_matrix (y : Mixed k)
    (ℓ : R →ₗ[k] k) (eq : ∀ F, ℓ (Ordered.evaluate k (Net.graph w x) F) = first y F)
    (i : Fin 3) (b c : Fin 4) : ℓ (w^2 * matrix (a i) b c) = 0 := by
  have t := transfer_volume w x y ℓ eq (Fin.castAdd 4 i) (Fin.natAdd 3 b) (Fin.natAdd 3 c)
  simp only [columns_left,columns_right,first_axis,area_D,direction_cof] at t
  have e : cof x i = fun j => w * a i j := funext (h.wedge_entries i)
  have read : matrix (cof x i) b c = w*matrix (a i) b c := by
    rw [e]
    fin_cases b <;> fin_cases c <;> simp [matrix]
  rw [read,← mul_assoc,← pow_two] at t
  exact t.trans (by fin_cases b <;> fin_cases c <;> simp [matrix])

theorem transfer_second (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L)
    (y : Mixed k) (ℓ : R →ₗ[k] k)
    (eq : ∀ F, ℓ (Ordered.evaluate k (Net.graph w x) F) = first y F) :
    orderSpace V ρ 2 ≤ LinearMap.ker (ℓ.comp (LinearMap.mulLeft k (w^2))) := by
  let T := LinearMap.ker (ℓ.comp (LinearMap.mulLeft k (w^2)))
  have three : orderSpace V ρ 3 ≤ T := by
    rw [← h.gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ℓ (w^2*z j) = 0
    rw [← h.triple_entries]
    exact transfer_minors w x y ℓ eq j
  have lead : Forms k 2 ≤ f.leading (V ⊓ T) 2 := by
    refine Net.quadratic_span lin (h.mixed_onto o lin) _ ?_
    intro i j d
    have mem := matrix_mem (h.quadratic i) j d
    refine ⟨matrix (a i) j d,⟨⟨mem.1,h.transfer_matrix y ℓ eq i j d⟩,mem.2⟩,?_⟩
    rw [map_matrix,h.ea]
  intro u hu
  obtain ⟨b,hb,eb⟩ := lead (show f.lead 2 u ∈ Forms k 2 from f.lead_homogeneous 2 u)
  have ub : u-b ∈ orderSpace V ρ 2 := Submodule.sub_mem _ hu ⟨hb.1.1,hb.2⟩
  have higher : u-b ∈ orderSpace V ρ 3 :=
    ⟨ub.1,(f.lead_eq_zero_iff ub.2).mp (by rw [map_sub,eb,sub_self])⟩
  simpa only [sub_add_cancel] using T.add_mem (three higher) hb.1.2

/-- Every first-order normalized frame in the isotropic scheme is a
direction of the original threefold at the marking point. -/
theorem infinitesimal_graph (o : Orders V ρ) (lin : LinearMinors (f.leading V 3) L)
    (B : GenusTwelve.Net k) (good : GenusTwelve.Admissible B)
    (van : ∀ t c, GenusTwelve.contractedMinor ((B t).map (algebraMap k R))
      (Net.graph w x) c = 0)
    (y : Mixed k) (test : ∀ t c, GenusTwelve.contractedMinor
      ((B t).map (algebraMap k (Infinitesimal.DualNumber k))) (Net.graph 1 (direction y)) c = 0) :
    ∃ ℓ : Forms k 1 →ₗ[k] k, ∀ i j, ℓ ⟨L i j,lin.linear i j⟩ = y i j := by
  have sub := (h.graph_kernel o lin B good van).le.trans (kernel_inclusion B y test)
  obtain ⟨T,eq⟩ := linear_factor _ _ sub
  let U := orderSpace V ρ 1
  let G := (T.comp (LinearMap.mulLeft k (w^2))).comp U.subtype
  let F := ((f.lead 1).comp U.subtype).codRestrict (Forms k 1)
    (fun p => f.lead_homogeneous 1 p.val)
  have inc : LinearMap.ker F ≤ LinearMap.ker G := by
    intro b hb
    have ez : f.lead 1 b.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hb)
    have mem : b.val ∈ orderSpace V ρ 2 :=
      ⟨b.property.1,(f.lead_eq_zero_iff b.property.2).mp ez⟩
    exact h.transfer_second o lin y T eq mem
  obtain ⟨ℓ,t⟩ := linear_factor F G inc
  refine ⟨ℓ,fun i j => ?_⟩
  let p : U := ⟨x i j,h.tangent i j⟩
  have point : F p = ⟨L i j,lin.linear i j⟩ := Subtype.ext (h.ex i j)
  rw [← point,t]
  have entry := transfer_volume w x y T eq (Fin.castAdd 4 (nextRow i))
    (Fin.castAdd 4 (lastRow i)) (Fin.natAdd 3 j)
  simp only [columns_left,columns_right,double_read,atD,one_pow,one_mul] at entry
  exact entry

end Recovered
end FanoThreefolds.PanelE.GenusTwelveRecognition
