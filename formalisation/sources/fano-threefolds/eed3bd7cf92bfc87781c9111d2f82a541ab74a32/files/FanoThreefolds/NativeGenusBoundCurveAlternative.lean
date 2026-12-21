import FanoThreefolds.PanelEPointResiduals
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MMP.Mori (degreeOn)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z C : Scheme.{u}}

private theorem finite_closed_fibres [JacobsonSpace Z] (g : X ⟶ Z) [IsProper g]
    (h : ∀ z ∈ closedPoints Z, (g ⁻¹' {z}).Finite) : IsFinite g := by
  choose U inside fin using fun z : closedPoints Z =>
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton g z.1 (h z.1 z.2)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) U ?_ fin
  by_contra ne
  obtain ⟨z,out,closed⟩ := nonempty_inter_closedPoints (Z := ((iSup U : Z.Opens) : Set Z)ᶜ)
    (Set.nonempty_compl.2 fun e => ne (SetLike.coe_injective (e.trans Opens.coe_top.symm)))
    (iSup U).isOpen.isClosed_compl.isLocallyClosed
  exact out (Opens.mem_iSup.mpr ⟨⟨z,closed⟩,inside ⟨z,closed⟩⟩)

/-- Every nonfinite proper morphism of the threefold to a Jacobson scheme
contracts an actual integral closed curve over a closed point. -/
theorem finite_or_contracted [IsNoetherian X] [JacobsonSpace Z]
    (d : topologicalKrullDim X = 3) (g : X ⟶ Z) [IsProper g] :
    IsFinite g ∨ ∃ (D : X.IdealSheafData) (z : Z), IsIntegral D.subscheme ∧
      topologicalKrullDim D.subscheme = 1 ∧ IsClosed ({z} : Set Z) ∧
      Set.range (D.subschemeι ≫ g) = {z} := by
  by_cases h : ∀ z ∈ closedPoints Z, (g ⁻¹' {z}).Finite
  · exact Or.inl (finite_closed_fibres g h)
  push Not at h
  obtain ⟨z,hz,inf⟩ := h
  have cl : IsClosed ({z} : Set Z) := hz
  obtain ⟨D,intD,dim,sub⟩ := exists_integralClosedCurve_in_infiniteClosed (d := 3) d.le
    (cl.preimage g.continuous) inf
  letI := intD
  exact Or.inr ⟨D,z,intD,dim,cl,Set.range_eq_singleton (fun x : D.subscheme => sub x.2)⟩

theorem contracted_degree_zero (q : X ⟶ Spec (.of k)) [IsProper q]
    (r : Y ⟶ Spec (.of k)) [IsProper r] (j : X ⟶ Y) [IsProper j] (tri : j ≫ r = q)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (pol : (Scheme.Modules.pullback j).obj L ≅ A)
    [IsIntegral C] (i : C ⟶ X) [IsClosedImmersion i] (d : topologicalKrullDim C = 1)
    (pt : ∃ y : Y, Set.range (i ≫ j) = {y}) : degreeOn k q i d.le A = 0 := by
  letI : IsCurve k ((i ≫ j) ≫ r) :=
    { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := d }
  letI := isInvertible_pullbackObj j L
  exact (MMP.Mori.degreeOn_eq_of_iso k q i d.le pol.symm).trans
    ((MMP.Mori.degreeOn_pullback_eq_degreeOn_comp q r j i tri d.le L).trans
      (MMP.Mori.degreeOn_eq_zero_of_range_eq_singleton r (i ≫ j) L pt))

/-- For a proper birational factorization of a polarized map through a
normal variety finite over its image, either the contraction is an
isomorphism and the polarization is ample, or a closed integral curve
in a closed fibre has degree zero for the polarization. -/
theorem ample_or_contracted (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    (d : topologicalKrullDim X = 3) (r : Y ⟶ Spec (.of k)) [IsProper r]
    (j : X ⟶ Y) [IsProper j] (tri : j ≫ r = q)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] (amp : Scheme.Modules.IsAmple Y L)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (pol : (Scheme.Modules.pullback j).obj L ≅ A)
    (g : X ⟶ Z) [IsProper g] (v : Z ⟶ Y) [IsFinite v] [IsIntegral Z] [IsNormal Z]
    (bir : IsBirational g) (fac : g ≫ v = j) :
    (IsIso g ∧ Scheme.Modules.IsAmple X A) ∨
      ∃ (D : X.IdealSheafData) (z : Z) (dim : topologicalKrullDim D.subscheme = 1),
        IsIntegral D.subscheme ∧ IsClosed ({z} : Set Z) ∧ Set.range (D.subschemeι ≫ g) = {z} ∧
        degreeOn k q D.subschemeι dim.le A = 0 := by
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
  letI : IsNoetherian X := {}
  letI : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace (v ≫ r)
  rcases finite_or_contracted d g with fin | ⟨D,z,intD,dim,cl,eq⟩
  · letI := fin
    letI : IsFinite j := by rw [← fac]; infer_instance
    letI := isInvertible_pullbackObj j L
    exact Or.inl ⟨isIso_of_isIntegralHom_of_isBirational_of_isNormal g bir,
      Scheme.Modules.isAmple_of_iso pol (isAmple_pullback_of_isFinite j L amp)⟩
  · letI := intD
    refine Or.inr ⟨D,z,dim,intD,cl,eq,contracted_degree_zero q r j tri L A pol
      D.subschemeι dim ⟨v z,?_⟩⟩
    rw [← fac,← Category.assoc]
    change Set.range (v ∘ (D.subschemeι ≫ g)) = _
    rw [Set.range_comp,eq,Set.image_singleton]

end FanoThreefolds.PanelE.GenusBound.Point
