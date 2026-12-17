import FanoThreefolds.NativeGenusBoundResidualRank
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor
import Mathlib.Tactic.Ring

/-! The elementary relation between four differences of products of
sections. Ratios on a nonempty open detect equality on an integral scheme. -/

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

def ProductSyzygy (μ : V →ₗ[k] V →ₗ[k] W) : Prop :=
  ∀ s, s ≠ 0 → ∀ a b c d e f g h u v w t,
    μ a c - μ b d = μ s u → μ a e - μ f g = μ s v →
    μ b e - μ h g = μ s w → μ f c - μ h d = μ s t →
    μ e u = μ c v - μ d w + μ g t

theorem syzygy_of_ratios {A : Type*} [CommRing A] (μ : V →ₗ[k] V →ₗ[k] W)
    (s : V) (r : V → A) (T : W →+ A) (inj : Function.Injective T)
    (one : r s = 1) (mul : ∀ x y, T (μ x y) = r x * r y) :
    ∀ a b c d e f g h u v w t,
    μ a c - μ b d = μ s u → μ a e - μ f g = μ s v →
    μ b e - μ h g = μ s w → μ f c - μ h d = μ s t →
    μ e u = μ c v - μ d w + μ g t := by
  intro a b c d e f g h u v w t pu pv pw pt
  have aux {x y z q j : V} (eq : μ x y - μ z q = μ s j) :
      r j = r x * r y - r z * r q := by
    simpa only [map_sub,mul,one,one_mul] using congrArg T eq.symm
  apply inj
  rw [map_add,map_sub,mul,mul,mul,mul,aux pu,aux pv,aux pw,aux pt]
  ring

end FanoThreefolds.PanelE.GenusBound.Products

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.ProjectiveFromSections (resM resT nvOpen eq_div div_smul eq_of_smul_eq_smul)
open FanoThreefolds.PanelB (polarizationProduct)
namespace FanoThreefolds.PanelE.GenusBound.Point
open Products

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance syzygyTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem generic_mem [IsIntegral X] (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (a : Γ(M, ⊤)) (ha : a ≠ 0) : genericPoint X ∈ nvOpen M a := by
  have ne := nonempty_nonvanishingLocus_of_ne_zero (X := X) M a ha
  rw [nonvanishingLocus_sectionsOfTop_eq] at ne
  obtain ⟨x,hx⟩ := ne
  exact (genericPoint_specializes x).mem_open (nvOpen M a).isOpen hx

private theorem res_injective [IsIntegral X] (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] {U : X.Opens} (hu : genericPoint X ∈ U) :
    Function.Injective (resT (L := M) U) := by
  intro x y e
  by_contra xy
  let a := x - y
  have az : resT U a = 0 :=
    (map_sub (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom x y).trans (sub_eq_zero.mpr e)
  let D := U ⊓ nvOpen M a
  letI : Nonempty D := ⟨⟨genericPoint X,hu,generic_mem M a (sub_ne_zero.mpr xy)⟩⟩
  have hd : D ≤ U := inf_le_left
  have zero : resT D a = 0 :=
    (Stacks.ProjectiveFromSections.resM_resT hd a).symm.trans
      ((congrArg (fun t : Γ(M, U) => resM hd t) az).trans
        (map_zero (M.presheaf.map (homOfLE hd).op).hom))
  have bad : (1 : Γ(X, D)) = 0 :=
    eq_of_smul_eq_smul a (show D ≤ nvOpen M a from inf_le_right)
      (by rw [one_smul,zero_smul,zero])
  exact one_ne_zero bad

private noncomputable def readRatio (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) {U : X.Opens}
    (hu : U ≤ nvOpen M s) : globalSectionsOverField k q M →+ Γ(X, U) where
  toFun x := Stacks.ProjectiveFromSections.div s hu (resT U x)
  map_zero' := by
    symm
    apply eq_div
    exact (zero_smul _ _).trans (map_zero (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom).symm
  map_add' x y := by
    symm
    apply eq_div
    rw [add_smul,div_smul,div_smul]
    exact (map_add (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom x y).symm

private theorem readRatio_injective [IsIntegral X] (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) {U : X.Opens}
    (hu : U ≤ nvOpen M s) (gen : genericPoint X ∈ U) :
    Function.Injective (readRatio q M s hu) := by
  intro x y h
  apply res_injective M gen
  exact (div_smul s hu (resT U x)).symm.trans
    ((congrArg (fun a : Γ(X, U) => a • resT U s) h).trans (div_smul s hu (resT U y)))

set_option maxHeartbeats 600000 in
theorem product_syzygy [IsIntegral X] (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] : ProductSyzygy (productMap q M) := by
  intro s hs
  let U := nvOpen M s
  have gen : genericPoint X ∈ U := generic_mem M s hs
  have hu : U ≤ nvOpen M s := le_rfl
  let N := Scheme.Modules.tensorObj M M
  let z : Γ(N, ⊤) := polarizationProduct M s s
  have hz : U ≤ nvOpen N z := (le_inf hu hu).trans
    (Stacks.SectionProduct.nvOpen_tensorSectionsAt M M s s).ge
  let r := readRatio q M s hu
  let T := readRatio q N z hz
  refine syzygy_of_ratios (productMap q M) s r T (readRatio_injective q N z hz gen) ?_ ?_
  · exact (eq_div s hu (one_smul _ _)).symm
  · intro x y
    rw [productMap_apply]
    have eq := Stacks.SectionProduct.map_tensorSectionsAt M M
      (homOfLE (le_top : U ≤ ⊤)) (show Γ(M, ⊤) from x) (show Γ(M, ⊤) from y)
    exact (congrArg (Stacks.ProjectiveFromSections.div (L := N) z hz) eq).trans
      (Stacks.SectionProduct.div_tensorSectionsAt M M s s hu hu (resT U x) (resT U y))

end FanoThreefolds.PanelE.GenusBound.Point
