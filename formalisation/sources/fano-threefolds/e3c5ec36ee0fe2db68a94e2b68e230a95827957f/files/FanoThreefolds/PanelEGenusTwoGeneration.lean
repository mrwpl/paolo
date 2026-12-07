import FanoThreefolds.PanelEGenusTwoTriple
import FanoThreefolds.PanelERegularPairAssembly

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Chow.BertiniChain (familyCut)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 800000 in
/-- A prime Fano threefold of volume two has an actual smooth integral anticanonical
complete-intersection curve, cut out by two sections over its original field. -/
theorem anticanonical_exists_smoothIntegralPair_of_volume_two {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    ∃ (t : A.sections) (b : Γ(A,⊤)), IsRegularSection _ _ t ∧
      let D := zeroScheme X A (t.eval (op ⊤))
      let i := D.subschemeι
      let G := (Scheme.Modules.pullback i).obj A
      letI := isInvertible_pullbackObj i A
      let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let q := C.subschemeι ≫ i ≫ s
      IsRegularSection _ _ z ∧ topologicalKrullDim C.subscheme = 1 ∧ Smooth q ∧ IsIntegral C.subscheme := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index vol => ?_
  obtain ⟨v,T,r,hr,cut,finite,len⟩ := anticanonical_exists_familyCut_lengthTwo s dim ample rho index vol
  letI : IsClosedImmersion r := hr
  letI : IsFinite (r ≫ s) := finite
  exact anticanonical_smoothIntegralPair_of_finiteTriple s dim A (Iso.refl A) ample
    (indexOneAnticanonicalGenerator s dim ample rho index) v r cut len

/-- The complete original anticanonical system generates at every stalk on a prime
Fano threefold of volume two (genus two). -/
theorem anticanonicalGlobalGeneration_of_volume_two {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index vol => ?_
  obtain ⟨t,b,rt,rz,dc,sm,_⟩ := anticanonical_exists_smoothIntegralPair_of_volume_two s dim ample rho index vol
  exact anticanonicalGeneration_of_smoothSectionCurve s dim A (Iso.refl A) ample t rt _ rz dc sm

end FanoThreefolds.PanelE

end
