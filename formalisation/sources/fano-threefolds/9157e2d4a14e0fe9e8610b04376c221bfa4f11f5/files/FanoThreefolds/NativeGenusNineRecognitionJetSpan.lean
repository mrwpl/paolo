import FanoThreefolds.NativeGenusNineRecognitionJetProducts
import FanoThreefolds.NativeGenusNineRecognitionLeadingSpan

open Module MvPolynomial
universe u v w
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusBound.Products Sym

namespace Leading

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W] {R : Type u} [CommRing R] [Algebra k R]
  {U : Seven k →ₗ[k] V} {r : Seven k →ₗ[k] PlaneForms k 2}
  {I : Seven k →ₗ[k] W} {J : W →ₗ[k] V} {A : V →ₗ[k] R}

private theorem restrict_matrix (L : R →ₗ[k] PlaneRing k)
    (a b : Six R) (x y : Six (PlaneRing k)) (t : R)
    (prod : ∀ i j, L (a i * b j) = x i * y j)
    (rel : mat a * mat b = t • (1 : Matrix (Fin 3) (Fin 3) R)) :
    mat x * mat y = L t • (1 : Matrix (Fin 3) (Fin 3) (PlaneRing k)) := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => L (M i j)) rel
  by_cases e : i = j <;>
    simpa only [Matrix.mul_apply,mat_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      map_sum,prod,e,if_true,if_false,mul_one,mul_zero,map_zero] using h

private theorem Jets.order_one (p : Jets U r A I J)
    {z : Seven k} (hz : r z = 0) (b : Six (Seven k)) (l : Six V) (w : V)
    (ind : LinearIndependent k (fun i => (r (b i)).val))
    (rel : Graph (A (U z)) (A ∘ (U ∘ b)) (A ∘ l) (A w)) :
    ∃ a : Six W, J ∘ a = l := by
  let x := fun i => (r (b i)).val
  let y := fun i => (p.r0 (l i)).val
  have eq := restrict_matrix p.read0 (A ∘ (U ∘ b)) (A ∘ l) x y (A (U z) * A w)
    (fun i j => p.mul0 (b i) (l j)) rel.mix
  have zero : p.read0 (A (U z) * A w) = 0 := by
    rw [p.mul0,hz,Submodule.coe_zero,zero_mul]
  rw [zero,zero_smul] at eq
  have hy : y = 0 := constant_kernel x y ind (fun i => (p.r0 (l i)).property) eq
  have mem (i : Fin 6) : ∃ w, J w = l i := by
    apply p.step0.le
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext (congrFun hy i)
  choose a ha using mem
  exact ⟨a,funext ha⟩

private theorem Jets.linear_ne (p : Jets U r A I J)
    {z : Seven k} (hz : r z = 0) (b : Six (Seven k)) (a : Six W) (w : V)
    (rank : cof (fun i => (r (b i)).val) ≠ 0)
    (rel : Graph (A (U z)) (A ∘ (U ∘ b)) (A ∘ (J ∘ a)) (A w)) :
    p.r1 ∘ a ≠ 0 := by
  intro zero
  have mem (i : Fin 6) : a i ∈ LinearMap.range I := by
    rw [← p.step1,LinearMap.mem_ker]
    exact congrFun zero i
  apply rank
  funext i
  obtain ⟨y,hy⟩ := mem i
  have eq := congrArg p.read2 (congrFun rel.cof_b i)
  change p.read2 (cof (A ∘ (U ∘ b)) i) = p.read2 (A (U z) * A (J (a i))) at eq
  rw [← hy,p.comp,p.mul2,hz,Submodule.coe_zero,zero_mul] at eq
  rw [cof_positions] at eq ⊢
  simpa only [diffProd,Function.comp_apply,map_sub,p.mul2,Pi.zero_apply] using eq

theorem Jets.leading (p : Jets U r A I J)
    {z : Seven k} (hz : r z = 0) (b : Six (Seven k)) (l : Six V) (w : V)
    (ind : LinearIndependent k (fun i => (r (b i)).val))
    (rank : cof (fun i => (r (b i)).val) ≠ 0)
    (rel : Graph (A (U z)) (A ∘ (U ∘ b)) (A ∘ l) (A w)) :
    p.r0 w ≠ 0 ∧ ∃ a : Six W, J ∘ a = l ∧ Submodule.span k (Set.range (p.r1 ∘ a)) = ⊤ ∧
      ∃ δ : PlaneRing k, δ ≠ 0 ∧ mat (fun i => (r (b i)).val) * mat (fun i => (p.r1 (a i)).val) =
        δ • (1 : Matrix (Fin 3) (Fin 3) (PlaneRing k)) := by
  obtain ⟨a,rfl⟩ := p.order_one hz b l w ind rel
  have ne := p.linear_ne hz b a w rank rel
  let x := fun i => (r (b i)).val
  let y := fun i => (p.r1 (a i)).val
  have eq := restrict_matrix p.read1 (A ∘ (U ∘ b)) (A ∘ (J ∘ a)) x y (A (U z) * A w)
    (fun i j => p.mul1 (b i) (a j)) rel.mix
  obtain ⟨nz,span⟩ := leading_span x (p.r1 ∘ a) _ ind rank ne eq
  refine ⟨?_,a,rfl,span,_,nz,eq⟩
  intro h
  obtain ⟨v,hv⟩ := p.step0.le (LinearMap.mem_ker.mpr h)
  apply nz
  rw [← hv,p.mul1,hz,Submodule.coe_zero,zero_mul]

private theorem full_step {D : Type*} [AddCommGroup D] [Module k D]
    (r : V →ₗ[k] D) (P : Submodule k V)
    (ker : LinearMap.ker r ≤ P) (surj : P.map r = ⊤) : P = ⊤ := by
  apply top_unique
  intro x _
  have mem : r x ∈ P.map r := surj.ge (Submodule.mem_top)
  obtain ⟨y,hy,eq⟩ := mem
  have h : x - y ∈ P := ker (LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self]))
  simpa only [sub_add_cancel] using P.add_mem h hy

private theorem Jets.span (p : Jets U r A I J)
    (l : Six V) (w : V) (nw : p.r0 w ≠ 0)
    (span : ∃ a : Six W, J ∘ a = l ∧ Submodule.span k (Set.range (p.r1 ∘ a)) = ⊤)
    (P : Submodule k V) (hw : w ∈ P) (hl : ∀ i, l i ∈ P)
    (hu : ∀ x, U x ∈ P) : P = ⊤ := by
  obtain ⟨a,rfl,ha⟩ := span
  have next : P.comap J = ⊤ := by
    apply full_step p.r1
    · rw [p.step1]
      rintro _ ⟨x,rfl⟩
      exact (show J (I x) ∈ P from (p.comp x).symm ▸ hu x)
    · apply top_unique
      rw [← ha]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨a i,hl i,rfl⟩
  apply full_step p.r0
  · rw [p.step0]
    rintro _ ⟨x,rfl⟩
    exact (show x ∈ P.comap J from next.ge Submodule.mem_top)
  · letI : Module.Finite k (PlaneForms k 0) :=
      Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) k 0)
    have dim : finrank k (PlaneForms k 0) = 1 := by
      rw [PlaneForms,finrank_homogeneousSubmodule,Fintype.card_fin]; decide
    have full : Submodule.span k {p.r0 w} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton nw,dim])
    apply top_unique
    rw [← full]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨w,hw,rfl⟩)

/-- Linear tests on the complete system used to compare the full
quadratic equation space at the image. -/
structure Witnesses (k : Type u) [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    (z : V) (b l : Six V) (w : V) : Prop where
  nz : z ≠ 0
  span : ∀ P : Submodule k V, z ∈ P → w ∈ P → (∀ i, b i ∈ P) → (∀ i, l i ∈ P) → P = ⊤
  free : ∀ x : Six (PlaneRing k), ∃ ρ : V →ₗ[k] PlaneRing k, ρ z = 0 ∧ ρ ∘ b = x
  point : ∃ ρ : V →ₗ[k] PlaneRing k, ρ z = 0 ∧ ρ ∘ b = 0 ∧ ρ ∘ l = 0 ∧ ρ w ≠ 0
  tangent : ∃ (ρ : V →ₗ[k] PlaneRing k) (x : Six (PlaneRing k)) (δ : PlaneRing k),
    ρ z = 0 ∧ ρ ∘ b = 0 ∧ LinearIndependent k x ∧ δ ≠ 0 ∧
      mat x * mat (ρ ∘ l) = δ • (1 : Matrix (Fin 3) (Fin 3) (PlaneRing k))

/-- The two adjugate blocks, the point coordinate and its opposite coordinate
span the complete system, by successively taking leading terms on the same plane. -/
theorem Jets.generate [CharZero k] [IsAlgClosed k] (p : Jets U r A I J)
    (f : Frame r) (onto : Function.Surjective r) {a : Vec (Six k)} (n : Net a)
    (e : Six k ≃ₗ[k] Six k) (eq : e.toLinearMap = cofactorAction n.T)
    (l : Six V) (w : V) (rel : Graph (A (U f.z))
      (A ∘ (U ∘ act e.symm.toLinearMap f.y)) (A ∘ l) (A w))
    (iu : Function.Injective U) (ij : Function.Injective J) :
    Witnesses k (U f.z) (U ∘ act e.symm.toLinearMap f.y) l w := by
  let L := (PlaneForms k 2).subtype.comp r
  let b := act e.symm.toLinearMap f.y
  have leading : L ∘ b = act e.symm.toLinearMap (Sym.sq MvPolynomial.X) := by
    have val : L ∘ f.y = Sym.sq MvPolynomial.X := funext f.read_y
    exact (act_map e.symm.toLinearMap f.y L).symm.trans (congrArg (act e.symm.toLinearMap) val)
  have ind : LinearIndependent k (L ∘ b) := by
    rw [leading]
    exact act_li e.symm _ (Fintype.linearIndependent_iff.mpr
      (fun c h i => congrFun (sq_independent c h) i))
  have rank : cof (L ∘ b) ≠ 0 := by
    rw [leading]
    exact f.inverse_cof_ne onto n e eq
  obtain ⟨nw,a₁,ha,span,δ,nz,diag⟩ := p.leading f.read_z b l w ind rank rel
  refine ⟨(map_ne_zero_iff U iu).mpr f.nz,?_,?_,?_,?_⟩
  · intro P hz hw hb hl
    apply p.span l w nw ⟨a₁,ha,span⟩ P hw hl
    have hy (i : Fin 6) : U (f.y i) ∈ P := by
      rw [← congrFun (act_inverse e.symm f.y) i,act,map_sum]
      exact Submodule.sum_mem _ fun j _ => by
        rw [map_smul]
        exact P.smul_mem _ (hb j)
    intro t
    obtain ⟨⟨c,d⟩,rfl⟩ := f.combine_bijective.2 t
    change U ((∑ i, c i • f.y i) + d • f.z) ∈ P
    rw [map_add,map_sum,map_smul]
    exact P.add_mem (Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact P.smul_mem _ (hy i))
      (P.smul_mem _ hz)
  · intro x
    obtain ⟨s,g,hy,hz⟩ := f.reframe e
    obtain ⟨t,ht,zero⟩ := g.assign x 0
    obtain ⟨d,hd⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr iu)
    have v (y) : t (d (U y)) = t y := congrArg t (LinearMap.congr_fun hd y)
    refine ⟨t.comp d,(v _).trans ((congrArg t hz.symm).trans zero),?_⟩
    exact funext fun i => (v _).trans ((congrArg t (congrFun hy.symm i)).trans (ht i))
  · let c := (PlaneForms k 0).subtype.comp p.r0
    have kill (x) : c (J x) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp (p.step0.ge (LinearMap.mem_range_self J x)))
    have kill' (x) : c (U x) = 0 := (congrArg c (p.comp x).symm).trans (kill (I x))
    refine ⟨c,kill' _,funext fun i => kill' (act e.symm.toLinearMap f.y i),?_,fun eq => nw (Subtype.ext eq)⟩
    rw [← ha]
    exact funext fun i => kill (a₁ i)
  · obtain ⟨d,hd⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ij)
    let t := (PlaneForms k 1).subtype.comp p.r1
    let c := t.comp d
    have val (y) : c (J y) = (p.r1 y).val := congrArg t (LinearMap.congr_fun hd y)
    have kill (x) : c (U x) = 0 := by
      rw [← p.comp,val]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp (p.step1.ge (LinearMap.mem_range_self I x)))
    refine ⟨c,L ∘ b,δ,kill _,funext fun i => kill (act e.symm.toLinearMap f.y i),ind,nz,?_⟩
    have eq : c ∘ l = fun i => (p.r1 (a₁ i)).val := by
      rw [← ha]
      exact funext fun i => val (a₁ i)
    rw [eq]
    exact diag

end Leading
end FanoThreefolds.PanelE.GenusNineRecognition
