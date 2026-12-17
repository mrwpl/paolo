import FanoThreefolds.PanelEGenusTwoBaseCurves
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.BasePointFree
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Generation
import StacksFrontier.AlgebraicGeometry.Picard.CurveLineBundles.RiemannRoch

/-! Restriction to curves of anticanonical degree two in the exceptional plane. -/

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.ProjectiveFromSections (GeneratesStalks nvOpen)

universe u

namespace FanoThreefolds.PanelE.GenusBound.Point

variable {k : Type u} [Field k]

private theorem lift_pencil {V W Z : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module k V] [Module k W] [Module k Z] (r : V →ₗ[k] W) (d : W →ₗ[k] Z)
    (dim : Module.finrank k W = 3) (len : Module.finrank k Z = 2)
    (onto : Function.Surjective (d.comp r)) (v : V) (nz : r v ≠ 0) (van : d (r v) = 0) :
    Function.Surjective r := by
  haveI : Module.Finite k W := Module.finite_of_finrank_pos (by omega)
  have sur : Function.Surjective d := fun z => by
    obtain ⟨a,ha⟩ := onto z
    exact ⟨r a,ha⟩
  have eq := d.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,len,dim] at eq
  have ker : LinearMap.ker d = Submodule.span k {r v} := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem (r v) _).2 van)
    rw [finrank_span_singleton nz]
    omega
  intro w
  obtain ⟨u,hu⟩ := onto (d w)
  change d (r u) = d w at hu
  have diff : w - r u ∈ LinearMap.ker d := by
    rw [LinearMap.mem_ker,map_sub,hu,sub_self]
  rw [ker,Submodule.mem_span_singleton] at diff
  obtain ⟨a,ha⟩ := diff
  exact ⟨a • v + u,by rw [map_add,map_smul,ha,sub_add_cancel]⟩

variable {C X : Scheme.{u}}

theorem length_two_zero (p : C ⟶ Spec (.of k)) [IsProper p] [IsIntegral C]
    (dim : topologicalKrullDim C ≤ 1) (G : C.Modules) [Stacks.Ample.IsInvertibleModule C G]
    (deg : invertibleCurveDegree k p dim G = 2) (v : Γ(G, ⊤)) (nz : v ≠ 0) :
    IsZeroDimensionalOfDegree ((zeroScheme C G v).subschemeι ≫ p) 2 := by
  let D := zeroScheme C G v
  let t := Stacks.SheafOfModules.sectionsOfTop G v
  have ht : t.eval (op ⊤) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top G v
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero G v nz
  letI : Algebra k Γ(D.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ p).appTop).hom.toAlgebra
  have eq := invertibleCurveDegree_eq_finrank_globalSections_zeroScheme_of_dim_le_one k p dim
    G t (ht.trans_ne nz) D (congrArg (zeroScheme C G) ht)
  rw [deg] at eq
  refine ⟨topologicalKrullDim_divisorSubscheme_le_zero dim D, ?_⟩
  exact_mod_cast eq.symm

private theorem double_restriction (q : X ⟶ Spec (.of k)) (A : X.Modules) (i : C ⟶ X)
    {T : Scheme.{u}} (j : T ⟶ C) (sur : Function.Surjective (pullbackSectionTop (j ≫ i) A)) :
    Function.Surjective ((recognitionRestriction (i ≫ q) ((Scheme.Modules.pullback i).obj A) j).comp
      (recognitionRestriction q A i)) := by
  let e := (Scheme.Modules.pullbackComp j i).app A
  intro y
  obtain ⟨v,hv⟩ := sur (e.hom.app ⊤ y)
  refine ⟨v,?_⟩
  change pullbackSectionTop j ((Scheme.Modules.pullback i).obj A) (pullbackSectionTop i A v) = y
  exact (pullbackSectionTop_comp j i A v).symm.trans
    ((congrArg (e.inv.app ⊤) hv).trans (Scheme.Modules.app_inv_app e ⊤ y))

private theorem pointwise_generation (q : X ⟶ Spec (.of k)) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (gen : GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)))
    (i : C ⟶ X) (x : C) : ∃ v : globalSectionsOverField k q A,
      x ∈ nvOpen ((Scheme.Modules.pullback i).obj A) (recognitionRestriction q A i v) := by
  obtain ⟨v,hv⟩ := (Stacks.AmpleImmersionReduction.generatesStalks_iff_forall_exists_mem
    (id : Γ(A, ⊤) → Γ(A, ⊤))).mp gen (i x)
  refine ⟨v,?_⟩
  change x ∈ nvOpen ((Scheme.Modules.pullback i).obj A) (pullbackSectionTop i A v)
  rw [← pullbackGlobalSections_eq_pullbackSectionTop]
  unfold nvOpen
  rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
  exact hv

private theorem section_through [IsAlgClosed k] (q : X ⟶ Spec (.of k)) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (gen : GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)))
    (i : C ⟶ X) [IsProper (i ≫ q)] (dim : topologicalKrullDim C ≤ 1)
    (deg : invertibleCurveDegree k (i ≫ q) dim ((Scheme.Modules.pullback i).obj A) = 2)
    (x : C) (hx : IsClosed ({x} : Set C)) :
    ∃ v : globalSectionsOverField k q A, recognitionRestriction q A i v ≠ 0 ∧
      x ∈ (zeroScheme C ((Scheme.Modules.pullback i).obj A)
        (recognitionRestriction q A i v)).support := by
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule C G := isInvertible_pullbackObj i A
  let p := i ≫ q
  letI : IsProper p := inferInstanceAs (IsProper (i ≫ q))
  let R := recognitionRestriction q A i
  obtain ⟨u,hu⟩ := pointwise_generation q A gen i x
  have pos : 0 < invertibleCurveDegree k p dim G :=
    lt_of_lt_of_eq (by decide : (0 : ℤ) < 2) deg.symm
  have someZero : ∃ y : C, y ∉ nvOpen G (R u) := by
    by_contra! all
    exact nvOpen_ne_top_of_invertibleCurveDegree_pos p dim G pos (R u)
      (eq_top_iff.mpr fun y _ => all y)
  obtain ⟨y,hy⟩ := someZero
  obtain ⟨b,hb⟩ := pointwise_generation q A gen i y
  letI : LocallyOfFiniteType p := IsProper.toLocallyOfFiniteType (f := p)
  let z := pointOfClosedPoint p x hx
  have zx : z (IsLocalRing.closedPoint k) = x :=
    pointOfClosedPoint_apply p x hx (IsLocalRing.closedPoint k)
  obtain ⟨c,hc⟩ := sectionRatio_at_rationalPoint p G (R b) (R u) z
    (pointOfClosedPoint_comp p x hx) (zx.symm ▸ hu)
  rw [zx] at hc
  refine ⟨b - c • u,?_,?_⟩
  · change R (b - c • u) ≠ 0
    rw [map_sub,map_smul]
    intro h
    let mul (a : Γ(C, ⊤)) (v : Γ(G, ⊤)) := a • v
    have h' := sub_eq_zero.mp h
    change R b = mul (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ _).hom c) (R u) at h'
    rw [appLE_top_top_eq_appTop] at h'
    change y ∈ Stacks.Ample.nonvanishingLocus G (R b) at hb
    rw [h'] at hb
    exact hy (Stacks.Ample.nonvanishingLocus_smul_subset G _ _ hb)
  · rw [map_sub,map_smul]
    exact hc

/-- On a genus-zero degree-two curve, separation of tests through a single
closed point implies that the ambient linear system restricts to the complete system. -/
theorem line_surjective [IsAlgClosed k] (q : X ⟶ Spec (.of k)) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (gen : GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)))
    (i : C ⟶ X) [IsIntegral C] [IsProper (i ≫ q)] (dim : topologicalKrullDim C ≤ 1)
    (zero : genus (i ≫ q) = 0)
    (deg : invertibleCurveDegree k (i ≫ q) dim ((Scheme.Modules.pullback i).obj A) = 2)
    (x : C) (hx : IsClosed ({x} : Set C))
    (sep : ∀ (D : C.IdealSheafData), IsZeroDimensionalOfDegree (D.subschemeι ≫ i ≫ q) 2 →
      x ∈ D.support → Function.Surjective (pullbackSectionTop (D.subschemeι ≫ i) A)) :
    Function.Surjective (pullbackSectionTop i A) := by
  let p := i ≫ q
  letI : IsProper p := inferInstanceAs (IsProper (i ≫ q))
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule C G := isInvertible_pullbackObj i A
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k p
  let R := recognitionRestriction q A i
  obtain ⟨v,nz,xz⟩ := section_through q A gen i dim deg x hx
  let D := zeroScheme C G (R v)
  have len : IsZeroDimensionalOfDegree (D.subschemeι ≫ p) 2 :=
    length_two_zero p dim G deg (R v) nz
  have onto := double_restriction q A i D.subschemeι (sep D len xz)
  have zeroD : recognitionRestriction p G D.subschemeι (R v) = 0 :=
    (pullbackGlobalSections_eq_pullbackSectionTop D.subschemeι G (R v)).symm.trans
      (pullbackGlobalSections_subschemeι_zeroScheme_eq_zero C G (R v))
  have rank : Module.finrank k (globalSectionsOverField k p G) = 3 := by
    rw [finrank_globalSectionsOverField]
    have d : invertibleCurveDegree k p dim G = 2 := deg
    have eq := finrank_cohomologyOverField_zero_eq_degree_add_one_of_genus_zero k p dim G zero
      (by rw [d]; decide)
    rw [d] at eq
    omega
  have last := recognitionPairSectionRank (D.subschemeι ≫ p)
    ((Scheme.Modules.pullback D.subschemeι).obj G) len
  exact lift_pencil R (recognitionRestriction p G D.subschemeι) rank last onto v nz zeroD

end FanoThreefolds.PanelE.GenusBound.Point
