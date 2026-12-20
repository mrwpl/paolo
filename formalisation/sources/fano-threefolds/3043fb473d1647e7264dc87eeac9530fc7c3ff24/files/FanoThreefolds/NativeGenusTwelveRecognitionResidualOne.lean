import FanoThreefolds.NativeGenusTwelveRecognitionResidualPencil
import FanoThreefolds.NativeGenusTwelveRecognitionQuarticKernel

/-! Products of a residual element by the triple sections give quartic
relations. Proportionality of the quartics makes their Koszul identity
impossible unless the residual is itself a sum of squares and products. -/

open Module MvPolynomial
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition
variable {k : Type u} [Field k] {R : Type v} [CommRing R] [Algebra k R]
  {ρ : R →ₐ[k] k} {V : Submodule k R} {z : Fin 4 → R}

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Residual

private theorem project (a : FourRing k) (i : Fin 4) :
    homogeneousComponent (2+1) (a*X i) = homogeneousComponent 2 a * X i := by
  let G := homogeneousSubmodule (Fin 4) k
  have proj (n : ℕ) (f : FourRing k) : GradedRing.proj G n f = homogeneousComponent n f := by
    rw [GradedRing.proj_apply, ← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply f n
  rw [← proj,← proj,GradedRing.proj_apply,GradedRing.proj_apply]
  exact DirectSum.coe_decompose_mul_add_of_right_mem G (i := 2) (a := a)
    (show (X i : FourRing k) ∈ G 1 from isHomogeneous_X k i)

theorem write_cube {T : R} {U : Submodule k R}
    (gen : Submodule.span k (Set.range z) = U) (x : R) (mem : x*T ∈ U^3) :
    ∃ H ∈ FourForms k 3, aeval z H = x*T := by
  rw [← gen,← eval_power] at mem
  exact mem

noncomputable def minor (H : Fin 4 → FourRing k) (i j : Fin 4) : FourRing k :=
  X i*H j-X j*H i

theorem minor_hom {H : Fin 4 → FourRing k} (h : ∀ i, H i ∈ FourForms k 3) (i j : Fin 4) :
    minor H i j ∈ FourForms k 4 :=
  ((isHomogeneous_X k i).mul (h j)).sub ((isHomogeneous_X k j).mul (h i))

theorem minor_eval {H : Fin 4 → FourRing k} {T : R} (e : ∀ i, aeval z (H i) = z i*T)
    (i j : Fin 4) : aeval z (minor H i j) = 0 := by
  rw [minor,map_sub,map_mul,map_mul,aeval_X,aeval_X,e,e]
  ring

theorem first_pair [IsDomain R] {T : R} {A B : FourRing k}
    (nz : z 0 ≠ 0) (h : A ∈ FourForms k 3) (ev : aeval z A = z 0*T)
    (eq : X (0 : Fin 4)*B-X (1 : Fin 4)*A = 0) :
    T ∈ (Submodule.span k (Set.range z))^2 := by
  have dv : X (0 : Fin 4) ∣ X (1 : Fin 4)*A := ⟨B,(sub_eq_zero.mp eq).symm⟩
  obtain ⟨a,ha⟩ := (X_dvd_mul_iff.mp dv).resolve_left (by simp)
  have cut := congrArg (homogeneousComponent (2+1)) ha
  rw [homogeneousComponent_eq_self (show A.IsHomogeneous (2+1) from h),mul_comm,project] at cut
  have read := congrArg (aeval z) cut
  rw [ev,map_mul,aeval_X,mul_comm _ (z 0)] at read
  have e := mul_left_cancel₀ nz read
  rw [e]
  exact power_eval (show homogeneousComponent 2 a ∈ FourForms k 2 from homogeneousComponent_mem _ _)

theorem incompatible {H : Fin 4 → FourRing k}
    (nz : minor H 0 1 ≠ 0) {a b : k} (ha : minor H 0 2 = a • minor H 0 1)
    (hb : minor H 1 2 = b • minor H 0 1) : False := by
  have e : X (2 : Fin 4) * minor H 0 1 = X (1 : Fin 4) * minor H 0 2 -
      X (0 : Fin 4) * minor H 1 2 := by unfold minor; ring
  rw [ha,hb,smul_eq_C_mul,smul_eq_C_mul,← mul_assoc,← mul_assoc,← sub_mul] at e
  have r := mul_right_cancel₀ nz e
  have bad := congrArg (eval ![(0:k),0,1,0]) r
  simpa using bad

end Residual

namespace Companion
open Residual
variable [CharZero k] [IsAlgClosed k] [IsDomain R]
    {f : Frame ρ} {d : Factor (f.leading V 3)} (g : Companion V f d) (o : Orders V ρ)

private theorem span_after_injection {E F : Type*}
    [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    (M : F →ₗ[k] F) (T : E →ₗ[k] F) (D : Submodule k F) (U : Submodule k E)
    (w : Fin 4 → F) (v : Fin 4 → E) (inj : Function.Injective M)
    (image : D.map M = U.map T) (gen : Submodule.span k (Set.range v) = U)
    (eq : ∀ i, T (v i) = M (w i)) : Submodule.span k (Set.range w) = D := by
  have same : M ∘ w = T ∘ v := funext fun i => (eq i).symm
  apply Submodule.map_injective_of_injective inj
  calc
    _ = Submodule.span k (Set.range (M ∘ w)) := by rw [Set.range_comp,Submodule.map_span]
    _ = Submodule.span k (Set.range (T ∘ v)) := by rw [same]
    _ = U.map T := by rw [Set.range_comp,Submodule.span_image,gen]
    _ = D.map M := image.symm

set_option maxHeartbeats 420000 in
include g in
theorem leading_basis (gen : Submodule.span k (Set.range z) = orderSpace V ρ 3)
    (hz : ∀ i, z i ∈ orderSpace V ρ 3) :
    ∃ w : Fin 4 → PlaneRing k, Submodule.span k (Set.range w) = d.B ∧
      ∀ i, f.lead 3 (z i) = d.h*w i := by
  let M : PlaneRing k →ₗ[k] PlaneRing k := LinearMap.mulLeft k d.h
  let T : R →ₗ[k] PlaneRing k := f.lead 3
  let w : Fin 4 → PlaneRing k := fun i => f.lead 2 (g.y ⟨z i,hz i⟩)
  have eq (i : Fin 4) : f.lead 3 (z i) = d.h*w i := g.linked ⟨z i,hz i⟩
  have inj : Function.Injective M := fun _ _ e => mul_left_cancel₀ d.ne e
  have image : d.B.map M = (orderSpace V ρ 3).map T := d.image
  have links (i : Fin 4) : T (z i) = M (w i) := eq i
  exact ⟨w,span_after_injection M T d.B (orderSpace V ρ 3) w z inj image gen links,eq⟩

include g o in
theorem residual_large : 2 ≤ finrank k (residualSpace V ρ) := by
  by_contra! h
  have bound : finrank k (residualSpace V ρ) ≤ 1 := by omega
  let Z := orderSpace V ρ 3
  letI := o.finite
  letI := finite_orderSpace V ρ 3
  have rk : finrank k Z = 4 := f.dim_third o
  have high : 3 ≤ finrank k (⊤ : Submodule k Z) := by rw [finrank_top,rk]; decide
  obtain ⟨u,_,v,_,nonzero⟩ := g.no_isotropic o ⊤ high
  let T := g.cross u v
  let e := Module.finBasisOfFinrankEq k Z rk
  let z := Z.subtype ∘ e
  have hz (i : Fin 4) : z i ∈ Z := (e i).property
  have lin : LinearIndependent k z := e.linearIndependent.map' Z.subtype Z.ker_subtype
  have gen : Submodule.span k (Set.range z) = Z := by
    rw [Set.range_comp,Submodule.span_image,e.span_eq,Submodule.map_subtype_top]
  obtain ⟨w,span,lead⟩ := g.leading_basis gen hz
  have prod (i : Fin 4) : z i*T ∈ Z^3 := g.multiply_residual o (e i) bound T (g.sixth u v)
  choose H hH eH using fun i => write_cube gen (z i) (prod i)
  have zero : minor H 0 1 = 0 := by
    by_contra nz
    obtain ⟨a,ha⟩ := f.quartic_comparison o gen d span hz lead (minor_hom hH 0 1)
      (minor_hom hH 0 2) nz (minor_eval eH 0 1) (minor_eval eH 0 2)
    obtain ⟨b,hb⟩ := f.quartic_comparison o gen d span hz lead (minor_hom hH 0 1)
      (minor_hom hH 1 2) nz (minor_eval eH 0 1) (minor_eval eH 1 2)
    exact incompatible nz ha hb
  have mem := first_pair (B := H 1) (lin.ne_zero 0) (hH 0) (eH 0) zero
  rw [gen,pow_two] at mem
  exact nonzero ((g.pairing_zero u v).mpr mem)

end Companion
end FanoThreefolds.PanelE.GenusTwelveRecognition
