import FanoThreefolds.PanelEDoubleQuadricGeometry

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelB.DegreeBound

universe u

namespace FanoThreefolds.PanelE.GenusSix

/-- The genuine integral intersection number ten precludes every nontrivial
positive integral Picard root. -/
theorem greatest_root_one_of_cube_ten {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (dim : topologicalKrullDim X ≤ 3)
    (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dim A = 10) :
    IsGreatest {n : ℤ | 0 < n ∧ ∃ L : X.picardGroup, X.picardClass A
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv) = n • L} 1 := by
  refine ⟨⟨by decide, _, (one_zsmul _).symm⟩, ?_⟩
  rintro n ⟨npos,c,root⟩
  obtain ⟨L,i,rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  letI : Stacks.Ample.IsInvertibleModule X L := i.toAlgebraicGeometry
  have divides : n^3 ∣ (10:ℤ) := ⟨selfIntersectionNumber k s (𝟙 X) 3 dim L,
    vol.symm.trans (cube_of_picardClass_eq_zsmul s dim A L n root)⟩
  have lt : n < 3 := by
    by_contra! h
    exact (by decide : ¬ (3:ℤ)^3 ≤ 10)
      ((pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) h 3).trans
        (Int.le_of_dvd (by decide : 0 < (10:ℤ)) divides))
  by_contra! h
  have two : n = 2 := by omega
  exact (by decide : ¬ (2:ℤ)^3 ∣ 10) (two ▸ divides)

/-- For a Fano threefold of hyperplane cube ten, transfer of twice every Picard
class suffices for integral generation and for numerical Picard number one. -/
theorem picard_of_twice_in_degree_ten_hyperplane {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    [IsProper s] [IsIntegral X] (dim : topologicalKrullDim X = 3) (H : X.Modules)
    [h : Stacks.Ample.IsInvertibleModule X H] [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    (ample : Scheme.Modules.IsAmple X H) (fano : Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)))
    (vol : selfIntersectionNumber k s (𝟙 X) 3 dim.le H = 10)
    (twice : ∀ c : X.picardGroup, ∃ n : ℤ, (2:ℤ) • c = n • X.picardClass H h) :
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H h)) ∧ MMP.Mori.picardNumber s = 1 := by
  let h0 := X.picardClass H h
  let P := picardIntersection k s (𝟙 X) 3 dim.le
  have scl (n : ℤ) (c : X.picardGroup) : P (fun _ => n • c) = n^3 * P (fun _ => c) := by
    simpa using P.map_smul_univ (fun _ => n) (fun _ => c)
  have cube : P (fun _ => h0) = 10 :=
    (picardIntersection_picardClass k s (𝟙 X) 3 dim.le (fun _ => H)).trans vol
  have sur : Function.Surjective (zmultiplesHom X.picardGroup h0) := by
    intro c
    obtain ⟨n, hn⟩ := twice c
    have eq : (2:ℤ)^3 * P (fun _ => c) = n^3 * 10 := (scl 2 c).symm.trans
      ((congrArg (fun a : X.picardGroup => P (fun _ => a)) hn).trans ((scl n h0).trans (by rw [cube])))
    have even : (2:ℤ) ∣ 5 * n^3 := ⟨2 * P (fun _ => c), by nlinarith [eq]⟩
    have evenCube := (Int.prime_two.dvd_mul.mp even).resolve_left (by decide : ¬ (2:ℤ) ∣ 5)
    obtain ⟨m, hm⟩ := Int.prime_two.dvd_of_dvd_pow evenCube
    refine ⟨m, ?_⟩
    change m • h0 = c
    apply eq_of_sub_eq_zero
    apply fano_picard_numerical_kernel s dim fano
    intro C
    let δ := curvePicardDegree s C
    change δ (m • h0 - c) = 0
    have killed : (2:ℤ) • (m • h0 - c) = 0 := by
      rw [zsmul_sub, ← mul_zsmul, ← hm, ← hn, sub_self]
    have eq' := congrArg δ killed
    change δ ((2:ℤ) • (m • h0 - c)) = δ 0 at eq'
    rw [map_zero, map_zsmul, two_zsmul] at eq'
    omega
  let ℓ := P.toLinearMap (fun _ => h0) 0
  have value : ℓ h0 = 10 := by
    simpa [ℓ, MultilinearMap.toLinearMap_apply, Function.update_eq_self] using cube
  have inj : Function.Injective (zmultiplesHom X.picardGroup h0) := by
    intro a b eq
    change a • h0 = b • h0 at eq
    have h : a * 10 = b * 10 := by simpa [map_zsmul, value, zsmul_eq_mul] using congrArg ℓ eq
    omega
  obtain ⟨C⟩ := exists_properCurve_of_dim_three s dim
  exact ⟨⟨inj, sur⟩, picardNumber_one_of_ample_picardGenerator s H C ample sur⟩

end FanoThreefolds.PanelE.GenusSix
