import FanoThreefolds.NativeGenusBoundBirationalCube
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ContractedDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen

/-! Comparisons between two parametrizations of the same integral curve. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

variable {k : Type u} [Field k] {C X Z : Scheme.{u}}

/-- The map of the normalization followed by a closed immersion has
singleton fibres over a nonempty open. -/
theorem single_open [IsIntegral C] [IsIntegral Z] (b : C ⟶ Z)
    [IsProper b] [Surjective b] (bir : IsBirational b) (i : Z ⟶ X) [IsClosedImmersion i] :
    ∃ O : C.Opens, genericPoint C ∈ O ∧
      ∀ x ∈ O, ∀ y, (b ≫ i) y = (b ≫ i) x → y = x := by
  letI : Finite (irreducibleComponents C) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  letI : Finite (irreducibleComponents Z) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V,dense,iso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational b bir
    (Or.inl inferInstance) (Or.inl ⟨inferInstance,inferInstance⟩)
  let O := b ⁻¹ᵁ V
  letI : IsIso (b ∣_ V) := iso
  letI : IsOpenImmersion (O.ι ≫ b) := by
    unfold O
    rw [← morphismRestrict_ι]
    infer_instance
  obtain ⟨z,hz⟩ := dense.nonempty
  obtain ⟨c,rfl⟩ := b.surjective z
  refine ⟨O,(genericPoint_specializes c).mem_open O.isOpen hz,?_⟩
  intro x hx y eq
  have h : b y = b x := i.isClosedEmbedding.injective eq
  have hy : y ∈ O := by
    change b y ∈ V
    rw [h]
    exact hx
  have sub : (⟨y,hy⟩ : O) = ⟨x,hx⟩ := (O.ι ≫ b).isOpenEmbedding.injective h
  exact congrArg Subtype.val sub

/-- A morphism into the same reduced curve lifts to a self-map of the
normalization. Surjectivity to that curve follows from equality of supports. -/
theorem factors_over_curve [IsIntegral C] (I : X.IdealSheafData)
    (b : C ⟶ I.subscheme)
    (lift : ∀ h : C ⟶ I.subscheme, IsDominant h → ∃ σ : C ⟶ C, σ ≫ b = h)
    (g : C ⟶ X) (eq : Set.range g = (I.support : Set X)) :
    ∃ σ : C ⟶ C, σ ≫ b ≫ I.subschemeι = g := by
  obtain ⟨h,fac⟩ := (I.exists_lift_subschemeι_iff_range_subset_support g).mpr eq.subset
  letI : Surjective h := by
    constructor
    intro z
    have hz : I.subschemeι z ∈ Set.range g := by rw [eq]; exact z.2
    obtain ⟨x,hx⟩ := hz
    refine ⟨x,I.subschemeι.isClosedEmbedding.injective ?_⟩
    change (h ≫ I.subschemeι) x = I.subschemeι z
    rw [fac]
    exact hx
  obtain ⟨σ,lifted⟩ := lift h inferInstance
  exact ⟨σ,by rw [← Category.assoc,lifted,fac]⟩

/-- Preservation of a nonzero degree forces a nonconstant self-map of a
normal proper curve to have degree one, hence to be an isomorphism. -/
theorem iso_of_fixed_degree [IsNormal C] (s : C ⟶ Spec (.of k)) [IsCurve k s] [IsProper s]
    (σ : C ⟶ C) (overk : σ ≫ s = s) (f g : C ⟶ X) (lift : σ ≫ f = g)
    (nc : ¬ ∃ y : X, Set.range g = {y})
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (d : topologicalKrullDim C ≤ 1)
    (neg : invertibleCurveDegree k s d ((Scheme.Modules.pullback f).obj H) < 0)
    (same : invertibleCurveDegree k s d ((Scheme.Modules.pullback g).obj H) =
      invertibleCurveDegree k s d ((Scheme.Modules.pullback f).obj H)) :
    IsIso σ := by
  letI : IsIntegral C := (isCurve_iff k s).mp inferInstance |>.1.toIsIntegral
  have nonconstant : ¬ ∃ y : C, ∀ x : C, σ.base x = y := by
    rintro ⟨y,all⟩
    apply nc
    refine ⟨f y,Set.range_eq_singleton fun x => ?_⟩
    rw [← lift,Scheme.Hom.comp_apply]
    exact congrArg (fun z => f z) (all x)
  letI : IsFinite σ := isFinite_of_not_constant k s s σ overk nonconstant
  letI : IsDominant σ := isDominant_of_not_constant k s s σ nonconstant
  let L := (Scheme.Modules.pullback f).obj H
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj f H
  let e : (Scheme.Modules.pullback σ).obj L ≅ (Scheme.Modules.pullback g).obj H :=
    (Scheme.Modules.pullbackComp σ f).app H ≪≫ (Scheme.Modules.pullbackCongr lift).app H
  have formula := invertibleCurveDegree_pullback_eq_degreeOver_mul k s s σ overk nonconstant L
  have eq : (degreeOver σ : ℤ) * invertibleCurveDegree k s d L =
      invertibleCurveDegree k s d L :=
    formula.symm.trans ((invertibleCurveDegree_eq_of_iso k s d e).trans same)
  have one : (degreeOver σ : ℤ) = 1 :=
    mul_right_cancel₀ neg.ne (eq.trans (one_mul _).symm)
  have bir : IsBirational σ := (Point.degree_one_iff_isBirational σ).mp (by exact_mod_cast one)
  exact isIso_of_isIntegralHom_of_isBirational_of_isNormal σ bir

end FanoThreefolds.PanelE.GenusBound.Movable
