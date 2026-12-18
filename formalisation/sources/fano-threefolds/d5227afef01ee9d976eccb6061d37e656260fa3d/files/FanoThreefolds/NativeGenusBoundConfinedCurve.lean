import FanoThreefolds.NativeGenusBoundCurveMarks
import FanoThreefolds.NativeGenusBoundMapLift
import FanoThreefolds.NativeGenusBoundThreeMarks
import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection

/-! A negative curve confined to a pencil base cannot have rational normalization
on a smooth threefold when its canonical degree is negative. -/

open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

variable {k : Type u} [Field k] {X C : Scheme.{u}}

/-- Every negative parametrization of an integral proper curve has
nonconstant image, and that image is again a curve. -/
theorem negative_image (s : C ⟶ Spec (.of k)) [IsProper s] [IsCurve k s]
    (p : X ⟶ Spec (.of k)) [IsProper p] (g : C ⟶ X) (hg : g ≫ p = s)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (neg : invertibleCurveDegree k s (IsCurve.topologicalKrullDim_eq_one (f := s)).le
      ((Scheme.Modules.pullback g).obj H) < 0) :
    (¬ ∃ y : X, Set.range g = {y}) ∧ IsClosed (Set.range g) ∧
      IsIrreducible (Set.range g) ∧ topologicalKrullDim (Set.range g) = 1 := by
  subst s
  letI : IsIntegral C := (isCurve_iff k (g ≫ p)).mp inferInstance |>.1.toIsIntegral
  letI : IsProper g := IsProper.of_comp g p
  have nc : ¬ ∃ y : X, Set.range g = {y} :=
    fun h => neg.ne (MMP.Mori.degreeOn_eq_zero_of_range_eq_singleton p g H h)
  refine ⟨nc,g.isClosedMap.isClosed_range,?_,?_⟩
  · simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ C).image g g.continuous.continuousOn
  · have curve := MMP.Mori.isCurve_imageι_comp p g nc
    rw [← MMP.Mori.range_imageι_eq_range p g,topologicalKrullDim_range_eq]
    exact curve.topologicalKrullDim_eq_one

variable [IsAlgClosed k]

set_option maxHeartbeats 650000 in
/-- For a normalization with genus zero and negative canonical degree, a
negative line bundle cannot confine all its negative maps to one fixed
closed subset of dimension at most one. -/
theorem not_confined (s : C ⟶ Spec (.of k)) [vc : IsProjectiveVariety k s]
    [IsCurve k s] [Smooth s] [IsNormal C]
    (p : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k p] [SmoothOfRelativeDimension 3 p]
    (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (b : C ⟶ I.subscheme) [IsProper b] [Surjective b] (bir : IsBirational b)
    (lift : ∀ h : C ⟶ I.subscheme, IsDominant h → ∃ σ : C ⟶ C, σ ≫ b = h)
    (overk : (b ≫ I.subschemeι) ≫ p = s) (gen : genus s = 0)
    (negK : letI := Stacks.Discriminant.isInvertible_relativeDifferentialForms p 3;
            invertibleCurveDegree k s (IsCurve.topologicalKrullDim_eq_one (f := s)).le
              ((Scheme.Modules.pullback (b ≫ I.subschemeι)).obj
                (Scheme.Hom.relativeDifferentialForms p 3)) < 0)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (neg : invertibleCurveDegree k s (IsCurve.topologicalKrullDim_eq_one (f := s)).le
      ((Scheme.Modules.pullback (b ≫ I.subschemeι)).obj H) < 0)
    (B : Set X) (closed : IsClosed B) (dim : topologicalKrullDim B ≤ 1)
    (confined : ∀ g : C ⟶ X, g ≫ p = s →
      invertibleCurveDegree k s (IsCurve.topologicalKrullDim_eq_one (f := s)).le
        ((Scheme.Modules.pullback g).obj H) < 0 → Set.range g ⊆ B) : False := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p vx.isProjective
  letI : IsQuasiProjectiveVariety k p := IsProjectiveVariety.isQuasiProjectiveVariety k p
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := ⟨⟩
  letI : TopologicalSpace.NoetherianSpace X := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := X)
  letI : IsIntegral C := vc.toIsVariety.toIsIntegral
  letI : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace s
  letI : IsProper s := isProper_of_isProjectiveMorphism s vc.isProjective
  let f := b ≫ I.subschemeι
  letI : IsProper f := inferInstanceAs (IsProper (b ≫ I.subschemeι))
  have d := IsCurve.topologicalKrullDim_eq_one (f := s)
  have df := (negative_image s p f overk H neg).2.2.2
  obtain ⟨O,go,single⟩ := single_open b bir I.subschemeι
  obtain ⟨x,inj,cx,one,isol,through⟩ :=
    choose_curve_marks d f df closed dim (confined f overk neg) O go single
  obtain ⟨g,hg,neq,sub,eq,agree⟩ :=
    move_three s p f overk gen negK H neg B confined x cx isol
  obtain ⟨nc,cg,ig,dg⟩ := negative_image s p g hg H (lt_of_eq_of_lt eq neg)
  have support : Set.range f = (I.support : Set X) := by
    change Set.range (I.subschemeι ∘ b) = _
    rw [Set.range_comp,Set.range_eq_univ.mpr b.surjective,Set.image_univ,I.range_subschemeι]
  have same := (through _ cg ig dg sub ⟨x 0,agree 0⟩).trans support
  obtain ⟨σ,fac⟩ := factors_over_curve I b lift g same
  have comm : σ ≫ s = s := calc
    _ = σ ≫ f ≫ p := congrArg (fun h => σ ≫ h) overk.symm
    _ = s := by rw [← Category.assoc,show σ ≫ f = g from fac,hg]
  letI : IsIso σ := iso_of_fixed_degree s σ comm f g fac nc H d.le neg eq
  exact neq (three_marks s gen f g σ comm fac x cx inj one agree)

/-- Apply confinement to the common zero set of two sections. -/
theorem pencil_confined [IsIntegral C] (s : C ⟶ Spec (.of k)) [IsProper s]
    (d : topologicalKrullDim C ≤ 1) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (u v : Γ(H, ⊤)) (g : C ⟶ X)
    (neg : invertibleCurveDegree k s d ((Scheme.Modules.pullback g).obj H) < 0) :
    Set.range g ⊆ ((zeroScheme X H u ⊔ zeroScheme X H v).support : Set X) := by
  rw [Scheme.IdealSheafData.support_sup]
  rintro _ ⟨x,rfl⟩
  exact ⟨negative_in_zero s d g H neg u x,negative_in_zero s d g H neg v x⟩

end FanoThreefolds.PanelE.GenusBound.Movable
