import FanoThreefolds.NativeGenusBoundTarget

open AlgebraicGeometry CategoryTheory
universe u

namespace FanoThreefolds.PanelE.GenusBound

/-- The remaining volumes after the lower bound and parity computation. -/
def forbiddenVolume (d : ℤ) : Prop := d = 20 ∨ 24 ≤ d

theorem forbiddenVolume_iff {d g : ℤ} (volume : d = 2 * g - 2) :
    forbiddenVolume d ↔ g = 11 ∨ 13 ≤ g := by
  unfold forbiddenVolume
  omega

theorem allowed_iff {d g : ℤ} (lo : 2 ≤ g) (volume : d = 2 * g - 2) :
    allowed g ↔ ¬ forbiddenVolume d := by
  rw [forbiddenVolume_iff volume]
  unfold allowed
  omega

/-- All the intrinsic numerical identities with the genus defined from the original
section space. In particular the integral generator does not require a projective model. -/
theorem intrinsic_numbers {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A a)) ∧
    FiniteDimensional k (globalSectionsOverField k s A) ∧
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 * anticanonicalGenus s - 2 ∧
    (Module.finrank k (globalSectionsOverField k s A) : ℤ) = anticanonicalGenus s + 2 ∧
    2 ≤ anticanonicalGenus s := by
  refine fun ample rho index => ?_
  obtain ⟨gen,fd,_,g,lo,vol,sec⟩ := genusNumericsStatement_proved k X s dim ample rho index
  have eq : anticanonicalGenus s = g := by
    unfold anticanonicalGenus
    rw [sec]
    omega
  rw [eq]
  exact ⟨gen,fd,vol,sec,lo⟩

/-- A reduction to two obstructions, retaining the same field and all the original
geometric hypotheses. -/
def VolumeExclusionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (X : Scheme.{u})
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3),
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    ¬ forbiddenVolume (selfIntersectionNumber k s (𝟙 X) 3 dim.le A)

theorem genusBound_iff_volumeExclusion :
    GenusBoundStatement.{u} ↔ VolumeExclusionStatement.{u} := by
  constructor
  · refine fun bound k _ _ _ X s _ _ dim ample rho index => ?_
    obtain ⟨_,_,vol,_,lo,_,_,ok⟩ := bound k X s dim ample rho index
    exact (allowed_iff lo vol).mp ok
  · refine fun exclude k _ _ _ X s _ _ dim ample rho index => ?_
    obtain ⟨gen,fd,vol,sec,lo⟩ := intrinsic_numbers s dim ample rho index
    have h := exclude k X s dim ample rho index
    have ok := (allowed_iff lo vol).mpr h
    have limits := mt (forbiddenVolume_iff vol).mpr h
    exact ⟨gen,fd,vol,sec,lo,by omega,by omega,ok⟩

end FanoThreefolds.PanelE.GenusBound
