import FanoThreefolds.NativeGenusBoundConicUpper
import FanoThreefolds.NativeGenusBoundFirstProductBound

/-! A reduction of the intrinsic bound to a minimal subsystem of
the actual anticanonical linear system in volume at least 28. -/

open AlgebraicGeometry CategoryTheory Module

universe u
namespace FanoThreefolds.PanelE.GenusBound
open LowGenus Products Ratio

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3)

/-- A minimal failure, embedded by the maps of Realized into the
first and second spaces of sections on this very threefold. -/
def HasCritical : Prop :=
  ∃ (V W : ModuleCat.{u} k) (fv : FiniteDimensional k V) (fw : FiniteDimensional k W),
    letI := fv
    letI := fw
    ∃ μ : V →ₗ[k] V →ₗ[k] W, ProductIdentity μ ∧ Realized s dy μ ∧ Critical μ

private theorem of_critical {V W : Type u}
    [AddCommGroup V] [Module k V] [fv : FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [fw : FiniteDimensional k W]
    (μ : V →ₗ[k] V →ₗ[k] W) (prim : ProductIdentity μ) (real : Realized s dy μ)
    (crit : Critical μ) : HasCritical s dy :=
  ⟨ModuleCat.of k V,ModuleCat.of k W,fv,fw,μ,prim,real,crit⟩

/-- The first product inequality already excludes volume twenty-six. -/
theorem no_volume_twentysix (v : AtVolume s dy 26) : False := by
  have v₉ : AtVolume s dy (2*((7+2 : ℕ) : ℤ)+8) := by norm_num; exact v
  obtain ⟨V,W,μ,vf,wf,prim,real,rank,cap⟩ := conic_upper (n:=7) s dy v₉ (by decide)
  letI := vf
  letI := wf
  have bound := first_bound (n:=9) s dy v₉ (by decide) μ prim real (by omega)
  omega

theorem critical_of_high_volume {n : ℕ}
    (v : AtVolume s dy (2*((n+2 : ℕ) : ℤ)+8)) (large : 8 ≤ n) : HasCritical s dy := by
  obtain ⟨V,W,μ,vf,wf,prim,real,rank,cap⟩ := conic_upper (n:=n) s dy v (by omega)
  letI := vf
  letI := wf
  by_contra none
  have exclude : ∀ {D : Type u} [AddCommGroup D] [Module k D] [FiniteDimensional k D]
      {F : Type u} [AddCommGroup F] [Module k F] [FiniteDimensional k F]
      (ν : D →ₗ[k] D →ₗ[k] F), ProductIdentity ν → Realized s dy ν → Critical ν → False := by
    intro D _ _ _ F _ _ _ ν prim' real' crit
    exact none (of_critical s dy ν prim' real' crit)
  have low := five_bound_of_no_critical (n:=n+2) s dy v (by omega) exclude μ prim real (by omega)
  omega

/-- All the exceptional volumes smaller than 28 have been eliminated
before passing to a minimal system. -/
theorem critical_of_forbidden {d : ℤ} (v : AtVolume s dy d) (bad : forbiddenVolume d) :
    28 ≤ d ∧ HasCritical s dy := by
  obtain ⟨_,_,deg,_⟩ := intrinsic_numbers s dy v.1 v.2.1 v.2.2.1
  have parity : d = 2 * anticanonicalGenus s - 2 := v.2.2.2.symm.trans deg
  have large : 28 ≤ d := by
    rcases bad with eq | high
    · exact (no_volume_twenty s dy ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.trans eq⟩).elim
    by_cases eq : d = 24
    · exact (no_volume_twentyfour s dy ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.trans eq⟩).elim
    by_cases eq' : d = 26
    · exact (no_volume_twentysix s dy ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.trans eq'⟩).elim
    omega
  let n := (anticanonicalGenus s - 7).toNat
  have eq : d = 2*((n+2 : ℕ) : ℤ)+8 := by unfold n; omega
  exact ⟨large,critical_of_high_volume (n:=n) s dy ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.trans eq⟩
    (by unfold n; omega)⟩

/-- The final geometric obstruction need only concern critical
systems on the original threefold, of volume at least 28. -/
theorem genusBound_of_no_critical
    (exclude : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
      (Z : Scheme.{u}) (t : Z ⟶ Spec (.of K)) [IsProjectiveVariety K t] [Smooth t]
      (dz : topologicalKrullDim Z = 3) (n : ℕ), 10 ≤ n →
      AtVolume t dz (2*(n : ℤ)+8) → ¬ HasCritical t dz) :
    GenusBoundStatement.{u} := by
  apply genusBound_iff_volumeExclusion.mpr
  refine fun K _ _ _ Z t _ _ dz ample rho index bad => ?_
  obtain ⟨_,_,deg,_⟩ := intrinsic_numbers t dz ample rho index
  obtain ⟨large,crit⟩ := critical_of_forbidden t dz ⟨ample,rho,index,rfl⟩ bad
  have lower : 28 ≤ 2 * anticanonicalGenus t - 2 := large.trans_eq deg
  let n := (anticanonicalGenus t - 5).toNat
  have eq : 2 * anticanonicalGenus t - 2 = 2*(n : ℤ)+8 := by unfold n; omega
  exact exclude K Z t dz n (by unfold n; omega) ⟨ample,rho,index,deg.trans eq⟩ crit

end FanoThreefolds.PanelE.GenusBound
