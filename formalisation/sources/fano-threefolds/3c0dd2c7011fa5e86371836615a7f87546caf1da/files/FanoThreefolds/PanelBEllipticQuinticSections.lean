import FanoThreefolds.IntrinsicGeneration
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.GlobalSections
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.Ideal.Quotient.Operations
import FanoThreefolds.PanelBSectionNormality
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoClassification
import StacksFrontier.AlgebraicGeometry.RelativeSpecRepresentability.Basic
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import FanoThreefolds.PanelBPencilPicard

section
section
open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible

private theorem finiteCut_constants (k : Type u) [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f] [IsIntegral C] :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
  letI : IsVariety k f := by constructor <;> infer_instance
  letI : IsProperVariety k f := (isProperVariety_iff k f).2 ⟨inferInstance, inferInstance⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  exact Stacks.AlgebraicGeometry.UnitsNormalProper.bijective_structMap k f

/-- A genus-one integral curve polarized in degree five separates all
nonempty finite closed subschemes of degree at most four, including
nonreduced schemes. The output uses the actual section pullback. -/
theorem genusOne_degreeFive_surjective_on_small_tests {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f] [IsIntegral C]
    (dim : topologicalKrullDim C=1) (hg : genus f=1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (degree : invertibleCurveDegree k f dim.le L=5)
    {Z : Scheme.{u}} (r : Z ⟶ C) [IsClosedImmersion r]
    {d : ℕ} (small : d ≤ 4) (positive : 0 < d) (hZ : IsZeroDimensionalOfDegree (r ≫ f) d) :
    Function.Surjective (pullbackSectionTop r L) := by
  letI := finiteCut_constants k f
  let S : CohenMacaulayCurveSituation := { k := k, X := C, f := f, dimension_one := dim }
  have nonempty : Nonempty Z := by
    obtain ⟨_, h⟩ := hZ
    by_contra hn
    letI : IsEmpty Z := not_nonempty_iff.mp hn
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ (r ≫ f).appTop).hom.toAlgebra
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  obtain ⟨hd,e⟩ := S.subschemeDegree_ker_eq_of_isZeroDimensionalOfDegree r hZ
  have bound : 2*(genus S.f : ℤ)-1+(S.subschemeDegree r.ker : ℤ) ≤
      invertibleCurveDegree S.k S.f S.dimension_one.le L := by
    change 2*(genus f : ℤ)-1+(S.subschemeDegree r.ker : ℤ) ≤ invertibleCurveDegree k f dim.le L
    rw [hg,e,degree]
    omega
  have h := (S.isGeneratedByGlobalSections_and_surjective_subschemeRestrictionπ L r.ker hd
    ⟨r.toImage nonempty.some⟩ bound).2
  have sur := S.surjective_pullbackSectionTop_subschemeι r.ker L
    ((surjective_cohomologyOverFieldMap_zero_iff k f _).mp h)
  rw [← Scheme.Hom.toImage_imageι r]
  exact surjective_pullbackSectionTop_comp_of_isIso _ _ L sur

end FanoThreefolds.PanelB
end

section
open Module LinearMap Submodule
universe u v
namespace FanoThreefolds.PanelB

/-- The degree-five finite hyperplane cut carries a nondegenerate multiplication
pairing. The geometric input says that sections still evaluate onto every
strict quotient of its finite algebra. Nilpotents are allowed. -/
theorem finiteCut_perfect_multiplication {k : Type u} [Field k] {A : Type v}
    [CommRing A] [Algebra k A] [FiniteDimensional k A]
    (W : Submodule k A) (one : (1:A) ∈ W) (codim : Module.finrank k (A ⧸ W)=1)
    (properTests : ∀ J : Ideal A, J ≠ ⊥ → J ≠ ⊤ →
      Function.Surjective (fun w : W => Ideal.Quotient.mk J w.val)) :
    ∃ residueFunctional : A →ₗ[k] k, LinearMap.ker residueFunctional = W ∧
      (∀ a, (∀ b, residueFunctional (a*b)=0) → a=0) ∧
      (let s : W := ⟨1,one⟩
       let K : Submodule k W := Submodule.span k {s}
       ∃ B : LinearMap.BilinForm k (W ⧸ K), B.IsSymm ∧ B.Nondegenerate ∧
         ∀ a b : W, B (K.mkQ a) (K.mkQ b) = residueFunctional (a.val*b.val)) := by
  classical
  let e : (A ⧸ W) ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ (codim.trans (Module.finrank_self k).symm)
  let residueFunctional := e.toLinearMap.comp W.mkQ
  have ker : LinearMap.ker residueFunctional = W := by
    ext a
    change e (W.mkQ a)=0 ↔ a∈W
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero W
  have mem (a : A) : residueFunctional a = 0 ↔ a ∈ W := by change a ∈ LinearMap.ker residueFunctional ↔ _; rw [ker]
  obtain ⟨y,ey⟩ := W.mkQ_surjective (e.symm 1)
  have value : residueFunctional y=1 := (congrArg e ey).trans (e.apply_symm_apply _)
  have notTop : W ≠ ⊤ := by
    intro eq
    have ly := (mem y).mpr (by rw [eq]; exact Submodule.mem_top)
    exact one_ne_zero (value.symm.trans ly)
  have noIdeal (J : Ideal A) (inside : ∀ a ∈ J, a ∈ W) : J=⊥ := by
    by_contra hJ
    have proper : J ≠ ⊤ := fun eq => notTop (top_unique fun a _ =>
      inside a (by rw [eq]; exact Submodule.mem_top))
    apply notTop
    apply top_unique
    intro a _
    obtain ⟨w,hw⟩ := properTests J hJ proper (Ideal.Quotient.mk J a)
    have div := (Ideal.Quotient.mk_eq_mk_iff_sub_mem w.val a).mp hw
    have difference : w.val - (w.val - a) ∈ W := W.sub_mem w.property (inside _ div)
    simpa only [sub_sub_cancel] using difference
  have perfect (a : A) (h : ∀ b, residueFunctional (a*b)=0) : a=0 := by
    let J := Ideal.span ({a} : Set A)
    have eJ : J=⊥ := noIdeal J fun b hb => by
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hb
      apply (mem b).mp
      rw [← hc, mul_comm c a]
      exact h c
    have aJ : a∈J := Ideal.mem_span_singleton_self a
    simpa only [eJ, Submodule.mem_bot] using aJ
  have radical (a : W) (ann : ∀ b : W, residueFunctional (a.val*b.val)=0) :
      ∃ c : k, a.val = c • (1:A) := by
    let c := residueFunctional (a.val*y)
    refine ⟨c,sub_eq_zero.mp (perfect (a.val-c • (1:A)) (fun b => ?_))⟩
    have inW : b-residueFunctional b • y ∈ W := (mem _).mp (by simp [value, smul_eq_mul])
    have killed := ann ⟨_,inW⟩
    change residueFunctional (a.val*(b-residueFunctional b • y))=0 at killed
    simp only [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul] at killed
    change residueFunctional (a.val*b)-residueFunctional b*c=0 at killed
    simpa only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, mul_comm c]
      using killed
  let oneW : W := ⟨1,one⟩
  let K : Submodule k W := Submodule.span k {oneW}
  let C : LinearMap.BilinForm k A := (LinearMap.mul k A).compr₂ residueFunctional
  let F := C.domRestrict₁₂ W W
  have killLeft : K ≤ F.ker := by
    apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change F oneW=0
    apply LinearMap.ext
    intro b
    change residueFunctional (1*b.val)=0
    simpa only [one_mul] using (mem _).mpr b.property
  have killRight : K ≤ F.flip.ker := by
    apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change F.flip oneW=0
    apply LinearMap.ext
    intro b
    change residueFunctional (b.val*1)=0
    simpa only [mul_one] using (mem _).mpr b.property
  let B : LinearMap.BilinForm k (W ⧸ K) := F.liftQ₂ K K killLeft killRight
  have formula (a b : W) : B (K.mkQ a) (K.mkQ b) = residueFunctional (a.val*b.val) := rfl
  have symm : B.IsSymm := by
    constructor
    intro a b
    obtain ⟨a,rfl⟩ := K.mkQ_surjective a
    obtain ⟨b,rfl⟩ := K.mkQ_surjective b
    rw [formula, formula, mul_comm]
  have separation : B.SeparatingLeft := by
    intro a h
    obtain ⟨a,rfl⟩ := K.mkQ_surjective a
    obtain ⟨c,hc⟩ := radical a fun b => (formula a b).symm.trans (h (K.mkQ b))
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext hc.symm⟩
  refine ⟨residueFunctional,ker,perfect,B,symm,⟨separation,fun a h => separation a fun b =>
    (symm.eq a b).trans (h b)⟩,formula⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible

private theorem rank_of_proper_finite_cut {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A] (five : Module.finrank k A = 5)
    (J : Ideal A) (nonzero : J ≠ ⊥) : Module.finrank k (A ⧸ J) ≤ 4 := by
  let K : Submodule k A := J.restrictScalars k
  have ne : K ≠ ⊥ := fun h => nonzero
    ((Submodule.restrictScalars_eq_bot_iff (S := k) (R := A) (M := A) (p := J)).mp h)
  have positive : 1 ≤ Module.finrank k K := Submodule.one_le_finrank_iff.mpr ne
  calc
    Module.finrank k (A ⧸ J) = Module.finrank k A - Module.finrank k K :=
      Submodule.finrank_quotient (R := k) J
    _ ≤ 4 := by rw [five]; omega

private theorem degree_of_finite_algebra_spec {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A] :
    IsZeroDimensionalOfDegree (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Module.finrank k A) := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite k A
  letI : DiscreteTopology (Spec (.of A)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum A))
  refine ⟨topologicalKrullDim_zero_of_discreteTopology _, ?_⟩
  exact (finrank_sections_specMap (CommRingCat.ofHom (algebraMap k A))).trans
    (congrArg (fun alg : Algebra k A => @Module.finrank k A _ _ alg.toModule)
      (toAlgebra_algebraMap (R := k) (S := A)))

/-- For a finite scheme over the field, the affine subscheme defined by
a proper ideal of its function algebra has degree the quotient dimension.
Its actual restriction on global functions is the quotient map. -/
theorem finiteCut_realizes_quotient {k : Type u} [Field k] {D : Scheme.{u}}
    (p : D ⟶ Spec (.of k)) [IsFinite p]
    (rank : letI := (ellipticGroundHom p).toAlgebra; Module.finrank k Γ(D, ⊤) = 5)
    (J : Ideal Γ(D, ⊤)) (nonzero : J ≠ ⊥) (proper : J ≠ ⊤) :
    letI := (ellipticGroundHom p).toAlgebra
    let Q := Γ(D, ⊤) ⧸ J
    ∃ r : Spec (.of Q) ⟶ D, IsClosedImmersion r ∧
      (∀ a : Γ(D, ⊤), r.appTop a = (Scheme.ΓSpecIso (.of Q)).inv (Ideal.Quotient.mk J a)) ∧
      0 < Module.finrank k Q ∧ Module.finrank k Q ≤ 4 ∧
      IsZeroDimensionalOfDegree (r ≫ p) (Module.finrank k Q) := by
  classical
  letI := (ellipticGroundHom p).toAlgebra
  letI : IsAffine D := isAffine_of_isAffineHom p
  let A := Γ(D, ⊤)
  let Q := A ⧸ J
  letI : FiniteDimensional k A := Module.finite_of_finrank_eq_succ (n := 4) rank
  letI : FiniteDimensional k Q := Module.Finite.of_surjective (Ideal.Quotient.mkₐ k J).toLinearMap
    (Ideal.Quotient.mk_surjective (I := J))
  letI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr proper
  let mk : Γ(D, ⊤) ⟶ CommRingCat.of Q := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let r : Spec (.of Q) ⟶ D := Spec.map mk ≫ D.isoSpec.inv
  have coord (a : A) : r.appTop a = (Scheme.ΓSpecIso (.of Q)).inv (mk a) := by
    change (Spec.map mk ≫ D.isoSpec.inv).appTop a = _
    rw [Scheme.Hom.comp_appTop, Stacks.RelativeSpec.isoSpec_inv_appTop]
    exact appTop_specMap_ΓSpecIso_inv mk a
  have onto : Function.Surjective r.appTop := by
    intro y
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (I := J) ((Scheme.ΓSpecIso (.of Q)).hom y)
    refine ⟨a,(coord a).trans ?_⟩
    change (Scheme.ΓSpecIso (.of Q)).inv (Ideal.Quotient.mk J a) = y
    rw [ha]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of Q)).hom_inv_id y
  have structureTriangle : r ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k Q)) := by
    change (Spec.map mk ≫ D.isoSpec.inv) ≫ p = _
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality p, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    change Ideal.Quotient.mk J (p.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) = algebraMap k Q a
    have scalar : p.appTop ((Scheme.ΓSpecIso (.of k)).inv a) = algebraMap k A a := by
      change p.appTop ((Scheme.ΓSpecIso (.of k)).inv a) = ellipticGroundHom p a
      exact (ConcreteCategory.congr_hom (appLE_top_top_eq_appTop p (by simp))
        ((Scheme.ΓSpecIso (.of k)).inv a)).symm
    exact (congrArg (Ideal.Quotient.mk J) scalar).trans (Ideal.Quotient.mk_algebraMap k J a)
  have positive : 0 < Module.finrank k Q := Module.finrank_pos_iff.mpr inferInstance
  have small : Module.finrank k Q ≤ 4 := rank_of_proper_finite_cut (k := k) (A := A) rank J nonzero
  refine ⟨r,IsClosedImmersion.of_surjective_of_isAffine r onto,coord,positive,small,?_⟩
  rw [structureTriangle]
  exact degree_of_finite_algebra_spec (k := k) (A := Q)

/-- The restrictions of linear sections, written as functions using a
frame on a degree-five divisor on an integral genus-one curve, evaluate
onto every nonzero proper quotient of its finite algebra. -/
theorem ellipticCut_evaluates_on_proper_quotients {k : Type u} [Field k] [IsAlgClosed k]
    {C D : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f] [IsIntegral C]
    (dim : topologicalKrullDim C=1) (hg : genus f=1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (degree : invertibleCurveDegree k f dim.le L=5) (i : D ⟶ C) [IsClosedImmersion i]
    [IsFinite (i ≫ f)]
    (rank : letI := (ellipticGroundHom (i ≫ f)).toAlgebra; Module.finrank k Γ(D, ⊤) = 5)
    (b : Γ((Scheme.Modules.pullback i).obj L, ⊤)) (frame : nvOpen _ b=⊤) :
    letI := (ellipticGroundHom (i ≫ f)).toAlgebra
    let W := (LinearMap.range (recognitionRestriction f L i)).comap
      (ellipticFrameMap (i ≫ f) _ b)
    ∀ J : Ideal Γ(D, ⊤), J ≠ ⊥ → J ≠ ⊤ →
      Function.Surjective (fun w : W => Ideal.Quotient.mk J w.val) := by
  classical
  let p := i ≫ f
  letI := (ellipticGroundHom p).toAlgebra
  let M := (Scheme.Modules.pullback i).obj L
  letI : Stacks.Ample.IsInvertibleModule D M := isInvertible_pullbackObj i L
  let W : Submodule k Γ(D, ⊤) :=
    (LinearMap.range (recognitionRestriction f L i)).comap (ellipticFrameMap p M b)
  change ∀ J : Ideal Γ(D, ⊤), J ≠ ⊥ → J ≠ ⊤ →
    Function.Surjective (fun w : W => Ideal.Quotient.mk J w.val)
  intro J nonzero proper c
  let Q := Γ(D, ⊤) ⧸ J
  let Z := Spec (.of Q)
  obtain ⟨r,hr,coord,pos,small,finiteTest⟩ := finiteCut_realizes_quotient p rank J nonzero proper
  letI : IsClosedImmersion r := hr
  have degTest : IsZeroDimensionalOfDegree ((r ≫ i) ≫ f) (Module.finrank k Q) := by
    simpa only [Category.assoc] using finiteTest
  have sur := genusOne_degreeFive_surjective_on_small_tests f dim hg L degree (r ≫ i) small pos degTest
  let N := (Scheme.Modules.pullback r).obj M
  letI : Stacks.Ample.IsInvertibleModule Z N := isInvertible_pullbackObj r M
  let b' : Γ(N, ⊤) := pullbackSectionTop r M b
  have frame' : nvOpen N b' = ⊤ := by
    change nvOpen N (pullbackSectionTop r M b) = ⊤
    rw [← pullbackGlobalSections_eq_pullbackSectionTop, show nvOpen N (pullbackGlobalSections r M b) =
      r ⁻¹ᵁ nvOpen M b from Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections r M b,
      frame]
    simp
  let y : Γ(N, ⊤) := (Scheme.ΓSpecIso (.of Q)).inv c • b'
  let e := (Scheme.Modules.pullbackComp r i).app L
  obtain ⟨s,hs⟩ := sur (e.hom.val.app (op ⊤) y)
  have twice : pullbackSectionTop r M (pullbackSectionTop i L s) = y := by
    rw [← pullbackSectionTop_comp r i L s,hs]
    exact Scheme.Modules.hom_app_inv_app e.symm _ y
  obtain ⟨a,ha⟩ := (ellipticFrameMap_bijective p M b frame).2 (pullbackSectionTop i L s)
  have eval : r.appTop a = (Scheme.ΓSpecIso (.of Q)).inv c := by
    apply (ellipticFrameMap_bijective (r ≫ p) N b' frame').1
    change r.appTop a • b' = y
    rw [← pullbackSectionTop_smul r M a b]
    exact (congrArg (pullbackSectionTop r M) ha).trans twice
  refine ⟨⟨a,⟨s,ha.symm⟩⟩,?_⟩
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of Q)).inv).1
  exact (coord a).symm.trans eval

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory Opposite Module
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
universe u v
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible

/-- Normalize the actual symmetric multiplication law integrally over the
original algebraically closed field. The vectors give a basis, so recovering
its five quadratic equations does not rely on a basis after field extension. -/
theorem ternary_orthonormal_basis {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (B : LinearMap.BilinForm k V) (symm : B.IsSymm) (sep : B.Nondegenerate)
    (rank : Module.finrank k V = 3) :
    ∃ b : Basis (Fin 3) k V, ∀ i j, B (b i) (b j) = if i=j then 1 else 0 := by
  classical
  letI : Invertible (2:k) := invertibleOfNonzero (by norm_num)
  obtain ⟨v,orth⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    (LinearMap.BilinForm.isSymm_iff.mp symm)
  let e := finCongr rank
  let w := v.reindex e
  have hw : B.IsOrthoᵢ w := by
    apply LinearMap.isOrthoᵢ_def.mpr
    intro i j ne
    simpa only [w,Basis.reindex_apply] using
      (LinearMap.isOrthoᵢ_def.mp orth (e.symm i) (e.symm j) (e.symm.injective.ne ne))
  have nonzero := hw.not_isOrtho_basis_self_of_separatingLeft sep.1
  choose a sq using (fun i => IsAlgClosed.isSquare (B (w i) (w i)))
  have nonzeroA (i : Fin 3) : a i ≠ 0 := by
    intro h
    exact nonzero i (by simpa [h] using sq i)
  let c := fun i => (Units.mk0 (a i) (nonzeroA i))⁻¹
  refine ⟨w.unitsSMul c,fun i j => ?_⟩
  rw [Basis.unitsSMul_apply,Basis.unitsSMul_apply]
  change B ((a i)⁻¹ • w i) ((a j)⁻¹ • w j) = _
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  by_cases h : i=j
  · subst j
    simp only [ite_true,sq i]
    field_simp [nonzeroA i]
  · rw [if_neg h,show B (w i) (w j)=0 from LinearMap.isOrthoᵢ_def.mp hw i j h]
    ring

/-- The degree-one and -two multiplication of the last Artinian reduction
of the section algebra of an integral elliptic quintic. The four-dimensional
space W is defined as the actual image on a length-five Cartier section via
a second, nowhere-zero-on-that-section, complete section. -/
theorem ellipticQuintic_artin_reduction {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of k)) [IsProper f] [IsIntegral C]
    (dim : topologicalKrullDim C = 1) (hg : genus f = 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (deg : invertibleCurveDegree k f dim.le L = 5)
    (five : Module.finrank k (globalSectionsOverField k f L) = 5) :
    ∃ (t : L.sections) (b : Γ(L, ⊤)), IsRegularSection C.sheaf.obj C.ringCatSheaf.property t ∧
      let D := zeroScheme C L (t.eval (op ⊤))
      let i := D.subschemeι
      let p := i ≫ f
      let M := (Scheme.Modules.pullback i).obj L
      let b' : Γ(M, ⊤) := pullbackSectionTop i L b
      letI := (ellipticGroundHom p).toAlgebra
      let A := Γ(D.subscheme, ⊤)
      let W := (LinearMap.range (recognitionRestriction f L i)).comap (ellipticFrameMap p M b')
      nvOpen M b' = ⊤ ∧ Module.finrank k A = 5 ∧ Module.finrank k W = 4 ∧
      ∃ (one : (1:A) ∈ W) (residueFunctional : A →ₗ[k] k), LinearMap.ker residueFunctional = W ∧
        let K : Submodule k W := Submodule.span k {⟨1,one⟩}
        ∃ (B : LinearMap.BilinForm k (W ⧸ K)) (v : Basis (Fin 3) k (W ⧸ K)),
          (∀ x y : W, B (K.mkQ x) (K.mkQ y) = residueFunctional (x.val*y.val)) ∧
          ∀ i j, B (v i) (v j) = if i=j then 1 else 0 := by
  classical
  have sep : SurjectsOnDegreeTwo f L := fun Z r hi test =>
    @genusOne_degreeFive_surjective_on_small_tests _ _ _ _ f _ _ dim hg L _ deg Z r hi 2
      (by decide) (by decide) test
  have gen := generatesStalks_id_of_surjectsOnDegreeTwo f L sep
  obtain ⟨t,reg⟩ := ellipticCut_exists_regular_section f L gen
  obtain ⟨b,cover⟩ := ellipticCut_exists_covering_section f dim.le L gen t reg
  refine ⟨t,b,reg,?_⟩
  let D := zeroScheme C L (t.eval (op ⊤))
  let i := D.subschemeι
  let p := i ≫ f
  let M := (Scheme.Modules.pullback i).obj L
  let b' : Γ(M,⊤) := pullbackSectionTop i L b
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection C L t).2 reg
  letI : IsFinite p := isFinite_divisorSubscheme k f dim.le D
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ f))
  letI : Stacks.Ample.IsInvertibleModule D.subscheme M := isInvertible_pullbackObj i L
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k p M
  letI := finiteDimensional_globalSectionsOverField k p M
  letI := (ellipticGroundHom p).toAlgebra
  let A := Γ(D.subscheme, ⊤)
  let F := ellipticFrameMap p M b'
  let R := recognitionRestriction f L i
  let W := (LinearMap.range R).comap F
  have full : nvOpen M b' = ⊤ := by
    change nvOpen M (pullbackSectionTop i L b) = ⊤
    rw [← pullbackGlobalSections_eq_pullbackSectionTop, show nvOpen M (pullbackGlobalSections i L b) =
      i ⁻¹ᵁ nvOpen L b from Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections i L b]
    apply top_unique
    intro x _
    have sx : i x ∈ D.supportSet := by
      have h : i x ∈ Set.range D.subschemeι := ⟨x,rfl⟩
      rwa [D.range_subschemeι] at h
    have both : i x ∈ nvOpen L (t.eval (op ⊤)) ⊔ nvOpen L b := cover.symm ▸ trivial
    exact both.resolve_left (fun u => ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L _ (i x)).mp u) sx)
  have bij := ellipticFrameMap_bijective p M b' full
  let e := LinearEquiv.ofBijective F bij
  letI : FiniteDimensional k A := e.symm.finiteDimensional
  have rankM : (Module.finrank k (globalSectionsOverField k p M) : ℤ) = 5 := by
    rw [finrank_globalSectionsOverField]
    exact (invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme_of_isRegularSection
      k f dim.le L t reg (forall_finiteDimensional_cohomologyOverField_unit k f)).symm.trans deg
  have rankSections : Module.finrank k (globalSectionsOverField k p M) = 5 := by
    exact_mod_cast rankM
  have rankA : Module.finrank k A = 5 := e.finrank_eq.trans rankSections
  letI := finiteCut_constants k f
  have rankR := ellipticCut_rank_restriction f L t reg
  rw [finrank_cohomologyOverField_unit_zero_eq_one, five] at rankR
  have rankW : Module.finrank k W = 4 := by
    have onto : LinearMap.range F = ⊤ := LinearMap.range_eq_top.mpr bij.2
    have restrict := Submodule.comap_equiv_self_of_inj_of_le (p := LinearMap.range R) bij.1
      (by rw [onto]; exact le_top)
    change Module.finrank k (LinearMap.range R) + 1 = 5 at rankR
    exact restrict.finrank_eq.trans (by omega)
  have one : (1:A) ∈ W := by
    refine ⟨b,?_⟩
    change b' = (1:A) • b'
    exact (one_smul _ _).symm
  have codim : Module.finrank k (A ⧸ W)=1 := by
    have total : Module.finrank k (A ⧸ W) + 4 = 5 :=
      (congrArg (fun n : ℕ => Module.finrank k (A ⧸ W) + n) rankW.symm).trans
        (W.finrank_quotient_add_finrank.trans rankA)
    exact Nat.add_right_cancel (show Module.finrank k (A ⧸ W) + 4 = 1 + 4 from total)
  have allTests := ellipticCut_evaluates_on_proper_quotients f dim hg L deg i rankA b' full
  obtain ⟨residueFunctional,ker,_,B,symmetric,perfect,formula⟩ := finiteCut_perfect_multiplication W one codim allTests
  let K : Submodule k W := Submodule.span k {⟨1,one⟩}
  have eq3 : Module.finrank k (W ⧸ K)=3 := by
    have hA : 0 < Module.finrank k A := by rw [rankA]; decide
    letI : Nontrivial A := Module.finrank_pos_iff.mp hA
    have z : (⟨1,one⟩ : W) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
    have kdim : Module.finrank k K=1 := finrank_span_singleton z
    have total : Module.finrank k (W ⧸ K) + 1 = 4 :=
      (congrArg (fun n : ℕ => Module.finrank k (W ⧸ K) + n) kdim.symm).trans
        (K.finrank_quotient_add_finrank.trans rankW)
    exact Nat.add_right_cancel (show Module.finrank k (W ⧸ K) + 1 = 3 + 1 from total)
  obtain ⟨v,delta⟩ := ternary_orthonormal_basis B symmetric perfect eq3
  exact ⟨full,rankA,rankW,one,residueFunctional,ker,B,v,formula,delta⟩

end FanoThreefolds.PanelB
end
end

section
section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelB

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
@[instance_reducible] noncomputable local instance integralPairMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- An integral surface section followed by an integral curve section, with
both equations coming from actual sections of the original polarization. -/
theorem degreeFive_exists_integral_pair {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (hH : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf H)
    (ample : Scheme.Modules.IsAmple X H)
    (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (degree : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H hH))) :
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧ IsRegularSection _ _ t ∧
      let D := zeroScheme X H (t.eval (op ⊤))
      let G := (Scheme.Modules.pullback D.subschemeι).obj H
      letI : Stacks.Ample.IsInvertibleModule _ G := isInvertible_pullbackObj D.subschemeι H
      IsIntegral D.subscheme ∧ ∃ b : Γ(H, ⊤),
        let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
        IsRegularSection _ _ z ∧ IsIntegral (zeroScheme D.subscheme G (z.eval (op ⊤))).subscheme := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have large : 3 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H := by rw [degree]; decide
  obtain ⟨a,b,nonzero,_,_,firstIntegral,_,_,restrictedNonzero,_,_,baseIntegral,_⟩ :=
    DegreeBound.primitive_smooth_reference_pencil_base s hd H ample square gen large
  let t := Stacks.SheafOfModules.sectionsOfTop H a
  have evaluated : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top H a
  have originalRegular := isRegularSection_of_eval_top_ne_zero H t (evaluated.trans_ne nonzero)
  refine ⟨t,evaluated.trans_ne nonzero,originalRegular,?_⟩
  rw [evaluated]
  let D := zeroScheme X H a
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj H
  letI : IsIntegral D.subscheme := firstIntegral
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i H b)
  have evaluatedSecond : z.eval (op ⊤) = pullbackGlobalSections i H b :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top G _
  have secondRegular := isRegularSection_of_eval_top_ne_zero G z
    (evaluatedSecond.trans_ne restrictedNonzero)
  let J := zeroScheme X H b
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  have cut : C = J.comap i := (congrArg (zeroScheme D.subscheme G) evaluatedSecond).trans
    (Stacks.Divisors.zeroScheme_pullback i H b)
  obtain ⟨e,_⟩ := DegreeBound.pencilBase_nestedIso D J C cut
  letI : IsIntegral (D ⊔ J).subscheme := baseIntegral
  have nestedIntegral : IsIntegral C.subscheme := IsIntegral.of_isIso e.hom
  exact ⟨firstIntegral,b,secondRegular,nestedIntegral⟩

end FanoThreefolds.PanelB
end
end

