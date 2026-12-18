import FanoThreefolds.NativeAllLabelsExistenceModel
import FanoThreefolds.CubicIndex

open AlgebraicGeometry CategoryTheory
open Stacks.SheafOfModules (schemeTensorPower)
universe u
namespace FanoThreefolds.PanelF.AllLabelsExistence

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Convert an actual tensor root and its maximality to divisibility of the
same class in the integral Picard group. -/
theorem greatest_of_power {A H : X.Modules} (a : Stacks.Ample.IsInvertibleModule X A)
    (h : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    {r : ℤ} (pos : 0 < r) (root : Nonempty (A ≅ schemeTensorPower X H h r))
    (bound : ∀ n : ℤ, 0 < n → ∀ (L : X.Modules)
      (i : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
      Nonempty (A ≅ schemeTensorPower X L i n) → n ≤ r) :
    IsGreatest {n : ℤ | 0 < n ∧ ∃ c : X.picardGroup, X.picardClass A
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 a) = n • c} r := by
  let hA := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 a
  refine ⟨⟨pos, X.picardClass H h,
    (tensorPowerIso_iff_picardClass_eq_zsmul A H hA h r).mp root⟩, ?_⟩
  rintro n ⟨hn,c,hc⟩
  obtain ⟨L,i,he⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  exact bound n hn L i ((tensorPowerIso_iff_picardClass_eq_zsmul A L hA i n).mpr
    (hc.trans (congrArg (fun z : X.picardGroup => n • z) he.symm)))

/-- The geometric and numerical assertions are all on the given morphism.
The cube is that of the intrinsic anticanonical sheaf. -/
theorem realizes_of_exact (s : X ⟶ Spec (.of k)) (r d : ℤ)
    (v : IsProjectiveVariety k s) (sm : Smooth s) (dim : topologicalKrullDim X = 3)
    (a : Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s)))
    (amp : letI := a
           Scheme.Modules.IsAmple X (sheafDual (canonicalBundle s)))
    (rho : letI := v
           MMP.Mori.picardNumber s = 1)
    (vol : letI := v
           letI := a
           selfIntersectionNumber k s (𝟙 X) 3 dim.le (sheafDual (canonicalBundle s)) = r ^ 3 * d)
    (idx : IsGreatest {n : ℤ | 0 < n ∧ ∃ c : X.picardGroup,
      X.picardClass (sheafDual (canonicalBundle s))
        ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 a) = n • c} r) :
    Realizes s r d := by
  refine ⟨v.toIsVariety.toIsIntegral, ⟨v,sm,dim,amp⟩, ⟨v,rho⟩, ?_, ⟨v,sm,dim,vol⟩⟩
  obtain ⟨⟨pos,c,hc⟩,greatest⟩ := idx
  refine ⟨⟨pos,v,sm,dim,c,hc⟩,?_⟩
  rintro n ⟨hn,_,_,_,L,hL⟩
  exact greatest ⟨hn,L,hL⟩

end FanoThreefolds.PanelF.AllLabelsExistence
