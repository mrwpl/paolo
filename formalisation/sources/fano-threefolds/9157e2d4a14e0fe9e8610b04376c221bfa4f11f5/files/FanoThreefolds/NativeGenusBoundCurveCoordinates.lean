import FanoThreefolds.NativeGenusBoundGeometricFibre
import FanoThreefolds.NativeGenusBoundLineSeparation
import FanoThreefolds.NativeGenusBoundRationalNormals
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeries
import StacksFrontier.AlgebraicGeometry.Curves.SingularGenusZero

/-! Linear normality of an embedded rational line or conic.
If the conic were given by a pencil, the coordinates would induce
only constant functions on the degree-two cut of one generator. -/

open AlgebraicGeometry CategoryTheory Module TopologicalSpace
open Stacks.ProjectiveFromSections (resT nvOpen eq_div)
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas (openCoeffHom coordRatio)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u v
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Point GenericLine LowGenus Projection
noncomputable section

attribute [local instance] recognitionDivisorInvertible
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X C S : Scheme.{u}} {m : ℕ}
    {V : Type v} [AddCommGroup V] [Module k V]

private theorem deficient_pair {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (r : V →ₗ[k] W) (e : ℕ) (small : e ≤ 2)
    (u v : V) (nz : r u ≠ 0) (ind : ∀ a : k, a • r u ≠ r v)
    (bad : ¬ e + 1 ≤ finrank k (LinearMap.range r)) :
    e = 2 ∧ ∀ w, ∃ a b : k, a • r u + b • r v = r w := by
  have independent : LinearIndependent k ![r v,r u] := linearIndependent_fin2.mpr ⟨nz,ind⟩
  have rank := finrank_span_eq_card independent
  rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at rank
  have sub : Submodule.span k ({r v,r u} : Set W) ≤ LinearMap.range r := by
    refine Submodule.span_le.mpr ?_
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | h
    · exact ⟨v,rfl⟩
    · exact ⟨u,(Set.mem_singleton_iff.mp h).symm⟩
  have lower := Submodule.finrank_mono sub
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  refine ⟨by omega,fun w => ?_⟩
  have mem : r w ∈ Submodule.span k ({r v,r u} : Set W) := eq.ge ⟨w,rfl⟩
  obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp mem
  exact ⟨b,a,(add_comm _ _).trans h⟩

private theorem constant_algebra {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (r : V →ₗ[k] A) (gen : Algebra.adjoin k (Set.range r) = ⊤)
    (g : A →ₐ[k] B) (sur : Function.Surjective g)
    (const : ∀ w, ∃ c : k, g (r w) = algebraMap k B c) : finrank k B ≤ 1 := by
  have sub : Algebra.adjoin k (Set.range r) ≤ (⊥ : Subalgebra k B).comap g := by
    apply Algebra.adjoin_le
    rintro _ ⟨w,rfl⟩
    obtain ⟨c,h⟩ := const w
    exact (show g (r w) ∈ (⊥ : Subalgebra k B) from Algebra.mem_bot.mpr ⟨c,h.symm⟩)
  rw [gen] at sub
  have onto : Function.Surjective (Algebra.linearMap k B) := by
    intro t
    obtain ⟨z,rfl⟩ := sur t
    have mem : g z ∈ (⊥ : Subalgebra k B) := sub (show z ∈ (⊤ : Subalgebra k A) from trivial)
    exact Algebra.mem_bot.mp mem
  exact (LinearMap.finrank_le_finrank_of_surjective onto).trans (finrank_self k).le

private theorem app_onto (f : S ⟶ X) [IsClosedImmersion f] {U : X.Opens}
    (aff : IsAffineOpen U) {T : S.Opens} (h : f ⁻¹ᵁ U = T) :
    Function.Surjective (f.appLE U T h.ge).hom := by
  subst h
  rw [Scheme.Hom.appLE_eq_app]
  exact f.app_surjective U aff

/-- The full nonvanishing chart, with its algebra generators. -/
def FullCharts (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (R : V →ₗ[k] globalSectionsOverField k s M) : Prop :=
  ∀ x : X, ∃ u : V, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
    ∃ eq : U = nvOpen M (R u),
      letI := (openCoeffHom s U).hom.toAlgebra
      let r := (frameMap s (readBasis (R u) eq.le)).comp R
      r u = 1 ∧ Algebra.adjoin k (Set.range r) = ⊤

theorem imageLinear_full (b : Basis (Fin (m+1)) k V)
    (z : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion z] :
    FullCharts (z ≫ projToSpecCoeff k m) (cutTwist z 1) (imageLinear b z) := by
  intro x
  have covered : x ∈ ⨆ i, subschemeChart z i := by rw [iSup_subschemeChart_eq_top]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp covered
  letI := chartAlgebra z i
  let M := cutTwist z 1
  let U := subschemeChart z i
  let t : Γ(M,⊤) := imageLinear b z (b i)
  have inside : U = nvOpen M t := by
    unfold t
    rw [imageLinear_basis]
    exact smallAmplePivot_open z i
  let r := (frameMap (z ≫ projToSpecCoeff k m) (readBasis t inside.le)).comp (imageLinear b z)
  have eq (l) : r (b l) = coordRatio z i l := by
    have h : resT (L:=M) U (imageLinear b z (b l)) = coordRatio z i l • resT U t := by
      unfold t
      rw [imageLinear_basis,imageLinear_basis]
      exact imageLinearForm_on_standardChart z i ⟨MvPolynomial.X l,MvPolynomial.isHomogeneous_X k l⟩
    exact (readBasis_apply t inside.le _).trans (eq_div t inside.le h.symm).symm
  refine ⟨b i,U,hi,isAffineOpen_subschemeChart z i,inside,(eq i).trans (normalized_self z i),?_⟩
  have inc : Set.range (coordRatio z i) ⊆ Set.range r := by
    rintro _ ⟨l,rfl⟩
    exact ⟨b l,eq l⟩
  exact top_unique ((chart_generated z i).ge.trans (Algebra.adjoin_mono inc))

variable (s : X ⟶ Spec (.of k)) (i : C ⟶ X) [IsClosedImmersion i]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (R : V →ₗ[k] globalSectionsOverField k s M)

set_option maxHeartbeats 450000 in
private theorem cut_constants (p : S ⟶ C) [IsClosedImmersion p]
    (u : V) (U : X.Opens) (aff : IsAffineOpen U)
    (inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U) (good : U ≤ nvOpen M (R u))
    (one : frameMap s (readBasis (R u) good) (R u) = 1)
    (gen : letI := (openCoeffHom s U).hom.toAlgebra
      Algebra.adjoin k (Set.range ((frameMap s (readBasis (R u) good)).comp R)) = ⊤)
    (van : ∀ w, ∃ a : k, recognitionRestriction (i ≫ s) ((Scheme.Modules.pullback i).obj M)
      p (curveForms s i M R (w - a • u)) = 0) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ (p ≫ i ≫ s).appTop).hom.toAlgebra
    finrank k Γ(S,⊤) ≤ 1 := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ (p ≫ i ≫ s).appTop).hom.toAlgebra
  let h := (p ≫ i).appLE U ⊤ inside
  have full : (p ≫ i) ⁻¹ᵁ U = ⊤ := eq_top_iff.mpr inside
  letI : IsAffine (⊤ : S.Opens).toScheme := (show IsAffineOpen (⊤ : S.Opens) from
    full ▸ aff.preimage (p ≫ i))
  letI : IsAffine S := IsAffine.of_isIso S.topIso.inv
  have tri : openCoeffHom s U ≫ h = (Scheme.ΓSpecIso (.of k)).inv ≫ (p ≫ i ≫ s).appTop := by
    unfold openCoeffHom h
    rw [Category.assoc,Scheme.Hom.appLE_comp_appLE,appLE_top_top_eq_appTop]
    rw [Category.assoc p i s]
  let g : Γ(X,U) →ₐ[k] Γ(S,⊤) :=
    { toRingHom := h.hom
      commutes' := fun a => ConcreteCategory.congr_hom tri a }
  let f := readBasis (R u) good
  let r := (frameMap s f).comp R
  refine constant_algebra r gen g (app_onto (p ≫ i) aff full) ?_
  intro w
  obtain ⟨a,ha⟩ := van w
  have hvan : pullbackGlobalSections p ((Scheme.Modules.pullback i).obj M)
      (recognitionRestriction s M i (R (w - a • u))) = 0 :=
    (restriction_value (i ≫ s) _ p _).symm.trans ha
  have eq : g (r (w - a • u)) = 0 := (frame_at_point s i p aff inside f _).mp hvan
  have ru : r u = 1 := one
  rw [map_sub,map_smul,ru,Algebra.smul_def,mul_one,map_sub,g.commutes] at eq
  exact ⟨a,sub_eq_zero.mp eq⟩

private theorem nonvanishing_restricted (x : C) (w : V) :
    x ∈ nvOpen ((Scheme.Modules.pullback i).obj M) (curveForms s i M R w) ↔
      i x ∈ nvOpen M (R w) := by
  change x ∈ nvOpen ((Scheme.Modules.pullback i).obj M) (pullbackSectionTop i M (R w)) ↔ _
  rw [← pullbackGlobalSections_eq_pullbackSectionTop]
  unfold nvOpen
  rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections] <;> rfl

private theorem field_subset (t : C ⟶ Spec (.of k)) (L : C.Modules)
    [Stacks.Ample.IsInvertibleModule C L] (c : k) (b : globalSectionsOverField k t L) :
    Stacks.Ample.nonvanishingLocus L (c • b : globalSectionsOverField k t L) ⊆
      Stacks.Ample.nonvanishingLocus L b := by
  let r : Γ(C,⊤) := (openCoeffHom t ⊤).hom c
  exact Stacks.Ample.nonvanishingLocus_smul_subset L r b

set_option maxHeartbeats 500000 in
/-- Embedded lines and conics have sufficiently many coordinates even
before knowing anything about the genus or the singularities. -/
theorem small_curve_range [IsAlgClosed k] [IsIntegral C] [IsProper (i ≫ s)]
    (charts : FullCharts s M R) (d : topologicalKrullDim C ≤ 1)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2) (deg : MMP.Mori.degreeOn k s i d M = (e : ℤ)) :
    e + 1 ≤ finrank k (LinearMap.range (curveForms s i M R)) := by
  let L := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj i M
  let r := curveForms s i M R
  let t := i ≫ s
  letI : IsProper t := inferInstanceAs (IsProper (i ≫ s))
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k t L
  letI := finiteDimensional_globalSectionsOverField k t L
  have degree : invertibleCurveDegree k t d L = (e : ℤ) := deg
  have base (x : C) : ∃ w, x ∈ nvOpen L (r w) := by
    obtain ⟨w,U,h,_,eq,_⟩ := charts (i x)
    exact ⟨w,(nonvanishing_restricted s i M R x w).mpr (eq.le h)⟩
  obtain ⟨u,U,hu,aff,eq,one,gen⟩ := charts (i (genericPoint C))
  have un : r u ≠ 0 := by
    have nz := (nonvanishing_restricted s i M R (genericPoint C) u).mpr (eq.le hu)
    exact fun h => Stacks.Ample.Γgerm_ne_zero_of_mem_nonvanishingLocus nz
      ((congrArg (L.presheaf.Γgerm (genericPoint C)).hom h).trans (map_zero _))
  have someZero : ∃ x : C, x ∉ nvOpen L (r u) := by
    by_contra! all
    exact nvOpen_ne_top_of_invertibleCurveDegree_pos t d L (by rw [degree]; omega)
      (r u) (eq_top_iff.mpr fun x _ => all x)
  obtain ⟨x,hx⟩ := someZero
  obtain ⟨v,hv⟩ := base x
  have vn : r v ≠ 0 := by
    exact fun h => Stacks.Ample.Γgerm_ne_zero_of_mem_nonvanishingLocus hv
      ((congrArg (L.presheaf.Γgerm x).hom h).trans (map_zero _))
  have ind (a : k) : a • r u ≠ r v := by
    intro he
    apply hx
    apply field_subset t L a (r u)
    rw [he]
    exact hv
  by_contra bad
  obtain ⟨two,span⟩ := deficient_pair r e small u v un ind bad
  let D := zeroScheme C L (r v)
  let p := D.subschemeι
  have len : IsZeroDimensionalOfDegree (p ≫ t) 2 :=
    length_two_zero t d L (by rw [degree,two] <;> norm_num) (r v) vn
  have inside : ⊤ ≤ (p ≫ i) ⁻¹ᵁ U := by
    intro a _
    apply eq.ge
    apply (nonvanishing_restricted s i M R (p a) u).mp
    obtain ⟨w,hw⟩ := base (p a)
    obtain ⟨c,b,h⟩ := span w
    change p a ∈ Stacks.Ample.nonvanishingLocus L (r w) at hw
    rw [← h] at hw
    rcases Stacks.Ample.nonvanishingLocus_add_subset L _ _ hw with left | right
    · exact field_subset t L c (r u) left
    · exact False.elim ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L (r v) (p a)).mp
        (field_subset t L b (r v) right) a.property)
  have van : recognitionRestriction t L p (r v) = 0 :=
    (pullbackGlobalSections_eq_pullbackSectionTop p L (r v)).symm.trans
      (pullbackGlobalSections_subschemeι_zeroScheme_eq_zero C L (r v))
  have low := cut_constants s i M R p u U aff inside eq.le one gen (fun w => by
    obtain ⟨a,b,h⟩ := span w
    refine ⟨a,?_⟩
    change recognitionRestriction t L p (r (w - a • u)) = 0
    rw [map_sub,map_smul,← h,add_comm,add_sub_cancel_right,map_smul,van,smul_zero])
  exact absurd (len.2.ge.trans low) (by decide)

/-- The system defining the projective embedding already supplies
every linear section on the curve of degree one or two. -/
theorem rational_coordinates [IsAlgClosed k] [IsIntegral C] [IsProper (i ≫ s)]
    (charts : FullCharts s M R) (d : topologicalKrullDim C ≤ 1) (zero : genus (i ≫ s) = 0)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2) (deg : MMP.Mori.degreeOn k s i d M = (e : ℤ)) :
    Function.Surjective (curveForms s i M R) := by
  let L := (Scheme.Modules.pullback i).obj M
  letI : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj i M
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (i ≫ s) L
  letI := finiteDimensional_globalSectionsOverField k (i ≫ s) L
  have rank := small_curve_range s i M R charts d e pos small deg
  have full := rational_sections (i ≫ s) d zero L e pos deg
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (full.le.trans rank)

private theorem regular_rational [IsAlgClosed k] (q : C ⟶ Spec (.of k))
    [IsCurve k q] [IsProper q] [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop)]
    (zero : genus q = 0) : Smooth q := by
  apply smooth_of_isRegular_over_perfectField
  apply ((isRegular_tfae C).out 2 1 rfl rfl).mp
  refine ⟨LocallyOfFiniteType.isLocallyNoetherian q,fun x => ?_⟩
  by_contra hx
  obtain ⟨K,_,_,_,_,_,_,_,⟨_,hlt⟩,_⟩ :=
    exists_projectiveLine_normalization_of_genus_eq_zero k q ⟨x,hx⟩ zero
  have := Module.finrank_of_bijective_algebraMap
    ⟨(algebraMap k K).injective,IsSepClosed.algebraMap_surjective k K⟩
  omega

/-- In particular the scheme image of a conic, once it has dimension
one and degree at most two, is smooth of genus zero. -/
theorem small_curve_rational [IsAlgClosed k] [IsIntegral C] [IsProper (i ≫ s)]
    (charts : FullCharts s M R) (d : topologicalKrullDim C = 1)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2) (deg : MMP.Mori.degreeOn k s i d.le M = (e : ℤ)) :
    genus (i ≫ s) = 0 ∧ Smooth (i ≫ s) := by
  let t := i ≫ s
  letI : IsProper t := inferInstanceAs (IsProper (i ≫ s))
  letI : IsCurve k t := (isCurve_iff k t).mpr ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := t)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := t)
    toQuasiCompact := ⟨fun _ _ hU => t.isProperMap.isCompact_preimage hU⟩ },d⟩
  letI := AlgebraicGeometry.isIso_globalSections_of_isAlgClosed k t
  let L := (Scheme.Modules.pullback i).obj M
  letI inv : Stacks.Ample.IsInvertibleModule C L := isInvertible_pullbackObj i M
  letI : L.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k t L
  letI := finiteDimensional_globalSectionsOverField k t L
  have rank : e + 1 ≤ finrank k (globalSectionsOverField k t L) :=
    (small_curve_range s i M R charts d.le e pos small deg).trans (Submodule.finrank_le _)
  rw [finrank_globalSectionsOverField] at rank
  obtain ⟨v,ind⟩ := exists_linearIndependent_of_le_finrank rank
  let series : LinearSeries k t d.le e e := {
    L := L, isInvertible := inv, degree_eq := deg,
    V := Submodule.span k (Set.range v)
    finrank_eq := by rw [finrank_span_eq_card ind,Fintype.card_fin] }
  have zero := genus_eq_zero_of_linearSeries_dimension_eq_degree t series rfl pos
  exact ⟨zero,regular_rational t zero⟩

end
end FanoThreefolds.PanelE.GenusBound.Ratio
