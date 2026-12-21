import FanoThreefolds.NativeGenusBoundProductRank
import FanoThreefolds.NativeGenusBoundResidualProducts
import FanoThreefolds.NativeGenusBoundSectionCost
import FanoThreefolds.PanelBSectionNormality
import FanoThreefolds.PanelEPointFiniteBase
import StacksFrontier.AlgebraicGeometry.SelfBraidingInvertible.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.BraidingScalar.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafBraidingSections
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection

/-! The rank bound for products on a modification, after subtracting
a common effective Cartier divisor from the primitive system. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open FanoThreefolds.PanelB (polarizationProduct polarizationProduct_section_arrow)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus Flag Products

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance residualRankTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

section Symmetry

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules

set_option maxHeartbeats 500000 in
theorem product_comm (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (a b : Γ(M, ⊤)) : polarizationProduct M a b = polarizationProduct M b a := by
  letI : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 inferInstance
  have h := Stacks.SelfBraidingInvertible.hasLocallySymmetricSquare_of_isInvertible
    X.ringCatSheaf.property M
  have e : Stacks.SheafOfModules.tensorSheafBraiding X.sheaf.obj X.ringCatSheaf.property M M =
      Iso.refl _ := by
    refine Stacks.SheafOfModules.tensorSheafBraiding_self_eq_refl_of_locally_eq
      X.sheaf.obj X.ringCatSheaf.property M fun U t => ?_
    obtain ⟨S,mem,symm⟩ := h U
    refine ⟨S,mem,fun V g hg => ?_⟩
    have eq := Stacks.SelfBraidingInvertible.braiding_app_eq_id
      (𝒪 := X.sheaf.obj) M.val (op V) (symm g hg)
    exact ConcreteCategory.congr_hom eq ((M.val ⊗ M.val).map g.op t)
  have swap := Stacks.SheafOfModules.tensorSheafBraiding_tensorSectionsAt X.sheaf.obj
    X.ringCatSheaf.property (op ⊤) M M a b
  rw [e] at swap
  exact swap

end Symmetry

private noncomputable def multiply_by (s : X ⟶ Spec (.of k)) (M : X.Modules)
    (a : globalSectionsOverField k s M) :
    globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k s (M ⊗ M) :=
  (globalSectionsOverFieldMap k s ((ρ_ M).inv ≫
    M ◁ M.unitHomEquiv.symm (Stacks.SheafOfModules.sectionsOfTop M a))).hom

private theorem multiply_by_apply (s : X ⟶ Spec (.of k)) (M : X.Modules)
    (a b : globalSectionsOverField k s M) :
    multiply_by s M a b = polarizationProduct M b a :=
  (polarizationProduct_section_arrow M (Stacks.SheafOfModules.sectionsOfTop M a) b).trans
    (congrArg (polarizationProduct M b) (Stacks.SheafOfModules.sectionsOfTop_eval_top M a))

private theorem multiply_by_comm (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (a b : globalSectionsOverField k s M) :
    multiply_by s M a b = multiply_by s M b a :=
  (multiply_by_apply s M a b).trans ((product_comm M b a).trans (multiply_by_apply s M b a).symm)

/-- Actual multiplication, bilinear over the original field. -/
noncomputable def productMap (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] :
    globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k s M →ₗ[k]
      globalSectionsOverField k s (M ⊗ M) where
  toFun := multiply_by s M
  map_add' a b := by
    apply LinearMap.ext
    intro c
    rw [LinearMap.add_apply,multiply_by_comm s M (a+b),map_add,
      multiply_by_comm s M c a,multiply_by_comm s M c b]
  map_smul' r a := by
    apply LinearMap.ext
    intro c
    change multiply_by s M (r • a) c = r • multiply_by s M a c
    rw [multiply_by_comm s M (r • a),map_smul,multiply_by_comm s M c a]

theorem productMap_apply (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (a b : globalSectionsOverField k s M) :
    productMap s M a b = polarizationProduct M a b :=
  (multiply_by_apply s M a b).trans (product_comm M b a)

theorem productMap_comm (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (a b : globalSectionsOverField k s M) :
    productMap s M a b = productMap s M b a :=
  multiply_by_comm s M a b

theorem productMap_locus (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (a b : globalSectionsOverField k s M) :
    Stacks.Ample.nonvanishingLocus (M ⊗ M) (productMap s M a b) =
      Stacks.Ample.nonvanishingLocus M a ∩ Stacks.Ample.nonvanishingLocus M b :=
  (congrArg (Stacks.Ample.nonvanishingLocus (M ⊗ M)) (productMap_apply s M a b)).trans
    (Stacks.SectionProduct.nonvanishingLocus_tensorSectionsAt M M a b)

theorem productMap_cancel [IsIntegral X] (s : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (a : globalSectionsOverField k s M) (an : a ≠ 0) :
    Function.Injective (productMap s M a) := by
  have nz (b : globalSectionsOverField k s M) (h : b ≠ 0) :
      genericPoint X ∈ Stacks.Ample.nonvanishingLocus M b := by
    have ne := nonempty_nonvanishingLocus_of_ne_zero (X := X) M b h
    rw [nonvanishingLocus_sectionsOfTop_eq] at ne
    obtain ⟨x,hx⟩ := ne
    exact (genericPoint_specializes x).mem_open (nonvanishingOpen X M b).isOpen hx
  intro x y h
  by_contra bad
  have hit : genericPoint X ∈ Stacks.Ample.nonvanishingLocus (M ⊗ M) (productMap s M a (x-y)) :=
    (productMap_locus s M a (x-y)).symm.subset ⟨nz a an,nz (x-y) (sub_ne_zero.mpr bad)⟩
  have zero : productMap s M a (x-y) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr h)
  have empty : Stacks.Ample.nonvanishingLocus (M ⊗ M) (productMap s M a (x-y)) = ∅ :=
    (congrArg (Stacks.Ample.nonvanishingLocus (M ⊗ M)) zero).trans (Stacks.Ample.nonvanishingLocus_zero _)
  exact empty.subset hit

variable [IsAlgClosed k] [CharZero k] [IsIntegral X]

set_option maxHeartbeats 550000 in
theorem residual_product_identity
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (f : X ⟶ Y) [IsIso f.c] [Surjective f]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s))) :
    ProductIdentity (productMap (f ≫ s) M) := by
  classical
  let H := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let V := globalSectionsOverField k (f ≫ s) M
  obtain ⟨L,inj,values⟩ := lift_system s f H M D e (f ≫ s) rfl (LinearMap.id : V →ₗ[k] V)
    Function.injective_id
  refine product_identity _ (productMap_comm _ _) (productMap_cancel _ _) ?_
  intro a b c t an eq
  by_contra! outside
  let T : Finset (globalSectionsOverField k s H) := {L c,L t}
  have transfer {z : V} (off : z ∉ Submodule.span k {a}) :
      L z ∉ Submodule.span k {L a} := by
    intro mem
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
    exact off (Submodule.mem_span_singleton.mpr ⟨r,inj ((map_smul L r a).trans hr)⟩)
  have avoids (z) (hz : z ∈ T) : z ∉ Submodule.span k {L a} := by
    change z ∈ insert (L c) {L t} at hz
    rcases Finset.mem_insert.mp hz with first | second
    · rw [first]
      exact transfer outside.1
    · rw [Finset.mem_singleton.mp second]
      exact transfer outside.2
  obtain ⟨amp,rho,index,_⟩ := v
  obtain ⟨y,_,on,off⟩ := primitiveMember_closedPoint_avoid_sections s dy H (Iso.refl H) amp
    (indexOneAnticanonicalGenerator s dy amp rho index) (L a)
    (fun z => an (inj (z.trans (map_zero L).symm))) T avoids
  obtain ⟨x,rfl⟩ := f.surjective y
  have hc := (values c x).mp (off (L c) (by simp [T]))
  have ht := (values t x).mp (off (L t) (by simp [T]))
  have same := (productMap_locus (f ≫ s) M a b).symm.trans
    ((congrArg (Stacks.Ample.nonvanishingLocus (M ⊗ M)) eq).trans (productMap_locus (f ≫ s) M c t))
  have both : x ∈ Stacks.Ample.nonvanishingLocus M a ∩ Stacks.Ample.nonvanishingLocus M b :=
    same.symm.subset ⟨hc.2,ht.2⟩
  have active := (values a x).mpr ⟨hc.1,both.1⟩
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (L a) (f x)).mp active on


/-- The dimension inequality for the complete residual series on the
modification, with no basepoint-freeness requirement. -/
theorem residual_rank
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dy d)
    (f : X ⟶ Y) [IsIso f.c] [Surjective f] [IsProper (f ≫ s)]
    (M : X.Modules) [iM : Stacks.Ample.IsInvertibleModule X M]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (large : 4 ≤ sections (f ≫ s) (pointLineClass M)) :
    4 * sections (f ≫ s) (pointLineClass M) - 6 ≤
      sections (f ≫ s) ((2 : ℤ) • pointLineClass M) := by
  let T := M ⊗ M
  let q := f ≫ s
  letI iT : Stacks.Ample.IsInvertibleModule X T :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : T.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q T
  letI := finiteDimensional_globalSectionsOverField k q M
  letI := finiteDimensional_globalSectionsOverField k q T
  have cls : pointLineClass T = (2 : ℤ) • pointLineClass M := by
    rw [two_zsmul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M iM iM
  have a : sections (f ≫ s) (pointLineClass M) =
      (Module.finrank k (globalSectionsOverField k q M) : ℤ) := sections_global q M iM
  have b : sections (f ≫ s) ((2 : ℤ) • pointLineClass M) =
      (Module.finrank k (globalSectionsOverField k q T) : ℤ) := by
    rw [← cls]
    exact sections_global q T iT
  rw [a] at large
  rw [a,b]
  have h : 4 * Module.finrank k (globalSectionsOverField k q M) - 6 ≤
      Module.finrank k (globalSectionsOverField k q T) :=
    product_rank (productMap q M) (productMap_comm q M)
      (residual_product_identity s dy v f M D e) (by omega)
  omega

end FanoThreefolds.PanelE.GenusBound.Point
