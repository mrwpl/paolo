import RationalCurves.RegularDistribution
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! A regular point on the image supplies a closed point with the
generic rank, since the regular split chart is open. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace
universe u
namespace RationalCurves
set_option backward.isDefEq.respectTransparency false

theorem marked_point {X C : Scheme.{u}} [IsIntegral X] [JacobsonSpace C]
    {T V : X.Modules} {i : V ⟶ dualSheaf T} (f : C ⟶ X)
    (a : C) (ha : f a ∈ Pfaffian.regular i) :
    ∃ c : C, IsClosed ({c} : Set C) ∧ f c ∈ Pfaffian.regular i ∧
      rankAtStalk V (f c) = rankAtStalk V (genericPoint X) := by
  rw [Pfaffian.regular,Opens.mem_iSup] at ha
  obtain ⟨r,hr⟩ := ha
  let U := Pfaffian.splitOpen i r
  have he : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨f a,trivial,hr⟩
  obtain ⟨c,hc,hclosed⟩ := nonempty_inter_closedPoints
    (show ((f ⁻¹ᵁ U : C.Opens) : Set C).Nonempty from ⟨a,hr⟩) (f ⁻¹ᵁ U).isOpen.isLocallyClosed
  have hc' : f c ∈ Pfaffian.splitOpen i r := hc
  refine ⟨c,hclosed,(le_iSup (Pfaffian.splitOpen i) r : U ≤ Pfaffian.regular i) hc',?_⟩
  exact (Pfaffian.stalk_on_split hc').trans (Pfaffian.stalk_on_split he).symm

end RationalCurves
