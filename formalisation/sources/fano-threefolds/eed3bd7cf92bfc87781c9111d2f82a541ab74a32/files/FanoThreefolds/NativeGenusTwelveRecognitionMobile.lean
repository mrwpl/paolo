import FanoThreefolds.NativeGenusTwelveRecognitionResidualSquare
import FanoThreefolds.NativeGenusTwelveRecognitionResidualRadical

/-! No common factor on the four leading cubics. The radical argument
produces a common nonzero residue whose products by two independent
sections are cubic polynomials in the triple sections. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

private theorem first_two_basis {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] (rk : finrank k E = 4) (D : Submodule k E) (dim : 2 ≤ finrank k D) :
    ∃ b : Fin 4 → E, LinearIndependent k b ∧ b 0 ∈ D ∧ b 1 ∈ D := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank dim
  let w := D.subtype ∘ v
  have hw : LinearIndependent k w := hv.map' D.subtype D.ker_subtype
  obtain ⟨a,ha⟩ := exists_linearIndependent_cons_of_lt_finrank hw (by rw [rk]; decide)
  obtain ⟨b,hb⟩ := exists_linearIndependent_cons_of_lt_finrank ha (by rw [rk]; decide)
  let e := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)
  refine ⟨(Fin.cons b (Fin.cons a w)) ∘ e,hb.comp e e.injective,?_,?_⟩
  · rw [Function.comp_apply,show e 0 = 2 by unfold e; decide]
    exact (v 0).property
  · rw [Function.comp_apply,show e 1 = 3 by unfold e; decide]
    exact (v 1).property

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {ρ : R →ₐ[k] k} {V : Submodule k R}

namespace Companion
open Residual
variable [CharZero k] [IsAlgClosed k] [IsDomain R] {f : Frame ρ} {d : Factor (f.leading V 3)} (g : Companion V f d)

private noncomputable def form : orderSpace V ρ 3 →ₗ[k] orderSpace V ρ 3 →ₗ[k] residualSpace V ρ where
  toFun x := (g.pairing x).codRestrict _ (g.pairing_mem x)
  map_add' x y := by
    refine LinearMap.ext fun t => Subtype.ext ?_
    let π := (squareSpace V ρ).mkQ
    change π (g.cross (x+y) t) = π (g.cross x t) + π (g.cross y t)
    rw [← map_add]
    apply congrArg π
    simp only [cross,map_add,Submodule.coe_add,add_mul,mul_add]
    ring
  map_smul' c x := by
    refine LinearMap.ext fun t => Subtype.ext ?_
    let π := (squareSpace V ρ).mkQ
    change π (g.cross (c • x) t) = c • π (g.cross x t)
    rw [← map_smul]
    apply congrArg π
    simp only [cross,map_smul,Submodule.coe_smul,smul_mul_assoc,mul_smul_comm,smul_sub]

private theorem alt (x : orderSpace V ρ 3) : g.form x x = 0 := by
  apply Subtype.ext
  change (squareSpace V ρ).mkQ (g.cross x x) = 0
  rw [cross,sub_self,map_zero]

private theorem skew (x y : orderSpace V ρ 3) : g.form x y = -g.form y x := by
  apply Subtype.ext
  let π := (squareSpace V ρ).mkQ
  change π (g.cross x y) = -π (g.cross y x)
  rw [← map_neg,cross,cross,neg_sub]

private theorem lift_product {T : R} {x y z : orderSpace V ρ 3}
    (hy : g.form x y = 0) (hz : g.form x z = 0) (c : k)
    (eq : c • g.pairing y z = (squareSpace V ρ).mkQ T) :
    x.val*T ∈ (orderSpace V ρ 3)^3 := by
  have diff : T-c • g.cross y z ∈ squareSpace V ρ := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (squareSpace V ρ).mkQ (T-c • g.cross y z) = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact eq.symm
  have first : x.val*(T-c • g.cross y z) ∈ (orderSpace V ρ 3)^3 := by
    rw [pow_succ',pow_two]
    exact Submodule.mul_mem_mul x.property diff
  have second := g.multiply_cross (s := x) (u := y) (v := z)
    (congrArg Subtype.val hy) (congrArg Subtype.val hz)
  rw [mul_sub,mul_smul_comm] at first
  simpa only [sub_add_cancel] using Submodule.add_mem _ first (Submodule.smul_mem _ c second)

variable (o : Orders V ρ)

include g o in
private theorem residue (rk : finrank k (residualSpace V ρ) = 2) :
    ∃ T ∉ squareSpace V ρ, ∃ D : Submodule k (orderSpace V ρ 3), 2 ≤ finrank k D ∧
      ∀ x : orderSpace V ρ 3, x ∈ D → x.val*T ∈ (orderSpace V ρ 3)^3 := by
  letI := o.finite
  letI := finite_orderSpace V ρ 3
  letI : FiniteDimensional k (residualSpace V ρ) :=
    Module.finite_of_finrank_pos (by rw [rk]; decide)
  have iso (D : Submodule k (orderSpace V ρ 3)) (h : 3 ≤ finrank k D) :
      ∃ u ∈ D, ∃ v ∈ D, g.form u v ≠ 0 := by
    obtain ⟨u,hu,v,hv,n⟩ := g.no_isotropic o D h
    exact ⟨u,hu,v,hv,fun e => n (congrArg Subtype.val e)⟩
  obtain ⟨L,one,D,dim,pairs⟩ := common_line (f.dim_third o) rk g.form g.alt g.skew iso
  have nl : L ≠ ⊥ := fun h => by rw [h,finrank_bot] at one; omega
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nl
  obtain ⟨T,_,eq⟩ := a.property
  have hT : T ∉ squareSpace V ρ := fun h => na (Subtype.ext (eq.symm.trans
    ((Submodule.Quotient.mk_eq_zero _).mpr h)))
  refine ⟨T,hT,D,dim,fun x hx => ?_⟩
  obtain ⟨y,z,hy,hz,n,mem⟩ := pairs x hx
  have line : Submodule.span k {g.form y z} = L :=
    Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
      (by rw [one,finrank_span_singleton n])
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line.ge ha)
  exact g.lift_product hy hz c ((congrArg Subtype.val hc).trans eq.symm)

include g o in
theorem impossible : False := by
  have high := g.residual_large o
  rcases f.residual_alternatives o d with low|⟨rk,x,hx,nx,all⟩
  · omega
  have bound := Quadrics.small_square d.quad d.rank hx nx all
  obtain ⟨T,nt,D,dim,kill⟩ := g.residue o rk
  let Z := orderSpace V ρ 3
  letI := o.finite
  letI := finite_orderSpace V ρ 3
  obtain ⟨b,ib,first,second⟩ := first_two_basis (f.dim_third o) D dim
  let z := Z.subtype ∘ b
  have hz (i : Fin 4) : z i ∈ Z := (b i).property
  have ind : LinearIndependent k z := ib.map' Z.subtype Z.ker_subtype
  have gen : Submodule.span k (Set.range z) = Z := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact hz i)) ?_
    rw [finrank_span_eq_card ind,Fintype.card_fin]
    exact (f.dim_third o).le
  have free := f.no_quartic o g bound gen hz
  obtain ⟨A,hA,eA⟩ := write_cube gen (z 0) (T := T) (kill _ first)
  obtain ⟨B,hB,eB⟩ := write_cube gen (z 1) (T := T) (kill _ second)
  let F : FourRing k := X (0 : Fin 4)*B-X (1 : Fin 4)*A
  have hF : F ∈ FourForms k 4 :=
    ((isHomogeneous_X k _).mul hB).sub ((isHomogeneous_X k _).mul hA)
  have zero : F = 0 := by
    refine free ⟨F,hF⟩ ?_
    change aeval z F = 0
    unfold F
    rw [map_sub,map_mul,map_mul,aeval_X,aeval_X,eB,eA]
    ring
  have sq := first_pair (B := B) (ind.ne_zero 0) hA eA zero
  rw [gen,pow_two] at sq
  exact nt sq

end Companion

namespace Frame
variable [CharZero k] [IsAlgClosed k] [IsDomain R]

theorem mobile (f : Frame ρ) (o : Orders V ρ) : CubicPair.Mobile (f.leading V 3) := by
  by_contra miss
  obtain ⟨d⟩ := Factor.of_not_mobile (f.leading_le V 3) (f.leading_third_rank o) miss
  obtain ⟨g⟩ := f.companion o d
  exact g.impossible o

end Frame
end FanoThreefolds.PanelE.GenusTwelveRecognition
