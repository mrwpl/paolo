import FanoThreefolds.NativeGenusBoundMovableGenus
import FanoThreefolds.PanelEPrimitiveBaseGeometry
import MMP.AlgebraicGeometry.Bertini.GeneralHyperplane
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

/-! A pencil on a smooth threefold with no fixed surface cuts a regular
pair after squaring both sections. This gives vanishing on the first
infinitesimal neighbourhood of any integral curve in the base. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor tensorSection)
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Movable

@[instance_reducible] noncomputable local instance squarePairTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem avoids_components [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (dx : topologicalKrullDim X = 3)
    (D : X.IdealSheafData) (cart : IsEffectiveCartierDivisor D)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (v : Γ(L, ⊤))
    (dim : topologicalKrullDim ((D ⊔ zeroScheme X L v).support : Set X) ≤ 1) :
    ∀ x ∈ genericPoints D.subscheme, D.subschemeι x ∈ nonvanishingOpen X L v := by
  intro x hx
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L v (D.subschemeι x)).2
  intro mem
  let W : Set D.subscheme := closure {x}
  let B := D ⊔ zeroScheme X L v
  have hit : D.subschemeι x ∈ B.support := by
    rw [show B = D ⊔ zeroScheme X L v from rfl,Scheme.IdealSheafData.support_sup]
    exact ⟨x.2,mem⟩
  have sub : D.subschemeι '' W ⊆ (B.support : Set X) :=
    Set.image_subset_iff.mpr (closure_minimal (Set.singleton_subset_iff.mpr hit)
      (B.support.isClosed.preimage D.subschemeι.continuous))
  have dw : topologicalKrullDim W = 2 := fixedCartier_componentDimension p 2
    (fun y => (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X p y).symm.trans dx)
    D cart ⟨W,hx⟩
  have h := (topologicalKrullDim_le_of_subset sub).trans dim
  have de : topologicalKrullDim (D.subschemeι '' W) = 2 :=
    (MMP.Threefold.Bridges.topologicalKrullDim_image_of_isEmbedding
      D.subschemeι.isClosedEmbedding.isEmbedding W).trans dw
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (de.ge.trans h)

set_option maxHeartbeats 600000 in
private theorem h1_from_pair [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] (dx : topologicalKrullDim X = 3)
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (a b : Γ(L, ⊤))
    (cart : IsEffectiveCartierDivisor (zeroScheme X L a))
    (base : topologicalKrullDim ((zeroScheme X L a ⊔ zeroScheme X L b).support : Set X) ≤ 1)
    (N M R : X.Modules) [Stacks.Ample.IsInvertibleModule X N]
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X R]
    (e : M ⊗ L ≅ N) (f : R ⊗ L ≅ M)
    (vn : Subsingleton (cohomologyOverField k p N 1))
    (vm : Subsingleton (cohomologyOverField k p M 2))
    (vr : Subsingleton (cohomologyOverField k p R 3))
    (I : X.IdealSheafData) (sub : zeroScheme X L a ⊔ zeroScheme X L b ≤ I) :
    Subsingleton (cohomologyOverField k (I.subschemeι ≫ p)
      ((Scheme.Modules.pullback I.subschemeι).obj N) 1) := by
  let z := Stacks.SheafOfModules.sectionsOfTop L a
  have eval : z.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top L a
  let D := zeroScheme X L (z.eval (op ⊤))
  have eq : D = zeroScheme X L a := congrArg (zeroScheme X L) eval
  have cd : IsEffectiveCartierDivisor D := eq.symm ▸ cart
  have reg := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L z).mp cd
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj L
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i L
  let t := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i L b)
  have reg' : IsRegularSection _ _ t :=
    fixedRegularPullback_of_avoids_generic p D cd L b
      (avoids_components p dx D cd L b (by rw [eq]; exact base))
  let Z := zeroScheme D.subscheme G (t.eval (op ⊤))
  let j := Z.subschemeι
  have pull : Z = (zeroScheme X L b).comap i := by
    dsimp only [Z,t]
    rw [Stacks.SheafOfModules.sectionsOfTop_eval_top]
    exact Stacks.Divisors.zeroScheme_pullback i L b
  have ker : (j ≫ i).ker = zeroScheme X L a ⊔ zeroScheme X L b := by
    change (Z.subschemeι ≫ D.subschemeι).ker = _
    rw [Scheme.Hom.ker_comp,Z.ker_subschemeι,pull,
      Stacks.IdealSheaf.map_comap_of_isClosedImmersion,D.ker_subschemeι,eq,sup_comm]
  have range : Set.range (j ≫ i) = ((zeroScheme X L a ⊔ zeroScheme X L b).support : Set X) := by
    rw [← ker,Scheme.Hom.support_ker,(j ≫ i).isClosedEmbedding.isClosed_range.closure_eq]
  have dim : topologicalKrullDim Z.subscheme ≤ 1 :=
    (topologicalKrullDim_range_eq (j ≫ i)).symm.le.trans
      ((congrArg (fun V : Set X => topologicalKrullDim V) range).le.trans base)
  refine h1_below p N (j ≫ i) dim ?_ I.subschemeι (ker.le.trans (sub.trans I.ker_subschemeι.ge))
  rw [Category.assoc]
  exact h1_pair p L z reg N M R e f vn vm vr t reg'

private theorem square_le {D I : X.IdealSheafData} [IsReduced I.subscheme]
    (inc : I.support ≤ D.support) : D ^ 2 ≤ I ^ 2 := by
  have h : D ≤ I := (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp inc).trans
    (I.eq_vanishingIdeal_of_isReduced_subscheme I.support rfl).ge
  rw [pow_two,pow_two]
  exact Scheme.IdealSheafData.le_def.mpr fun U =>
    Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h U) (Scheme.IdealSheafData.le_def.mp h U)

set_option maxHeartbeats 600000 in
/-- The actual squared sections cut out a closed subscheme containing the
first neighbourhood. Only three ambient cohomology groups need vanish. -/
theorem h1_squared_pair [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] (dx : topologicalKrullDim X = 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H] (u v : Γ(H, ⊤)) (nz : u ≠ 0)
    (base : topologicalKrullDim ((zeroScheme X H u ⊔ zeroScheme X H v).support : Set X) ≤ 1)
    (N M R : X.Modules) [Stacks.Ample.IsInvertibleModule X N]
    [Stacks.Ample.IsInvertibleModule X M] [Stacks.Ample.IsInvertibleModule X R]
    (e : M ⊗ (H ⊗ H) ≅ N) (f : R ⊗ (H ⊗ H) ≅ M)
    (vn : Subsingleton (cohomologyOverField k p N 1))
    (vm : Subsingleton (cohomologyOverField k p M 2))
    (vr : Subsingleton (cohomologyOverField k p R 3))
    (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (inc : I.support ≤ (zeroScheme X H u ⊔ zeroScheme X H v).support) :
    let J := I ^ 2
    Subsingleton (cohomologyOverField k (J.subschemeι ≫ p)
      ((Scheme.Modules.pullback J.subschemeι).obj N) 1) := by
  let L := H ⊗ H
  letI := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hH
  letI : Stacks.Ample.IsInvertibleModule X L :=
    (Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatSheaf.2 H H).toAlgebraicGeometry
  let a (w : Γ(H, ⊤)) : Γ(L, ⊤) := tensorSection H H ⊤ w w
  have sq (w : Γ(H, ⊤)) : zeroScheme X L (a w) = (zeroScheme X H w) ^ 2 :=
    (zeroSchemeTensor_productIdeals H H w w).trans (pow_two _).symm
  have cart : IsEffectiveCartierDivisor (zeroScheme X L (a u)) := by
    rw [sq]
    exact Stacks.Divisors.isEffectiveCartierDivisor_pow
      (isEffectiveCartierDivisor_zeroScheme_of_ne_zero H u nz) 2
  refine h1_from_pair p dx L (a u) (a v) cart ?_ N M R e f vn vm vr (I ^ 2) ?_
  · rw [sq,sq,Scheme.IdealSheafData.support_sup,
      Scheme.IdealSheafData.support_pow _ 2 (by decide),Scheme.IdealSheafData.support_pow _ 2 (by decide)]
    rw [Scheme.IdealSheafData.support_sup] at base
    exact base
  · rw [sq,sq]
    rw [Scheme.IdealSheafData.support_sup] at inc
    exact sup_le (square_le (inc.trans inf_le_left)) (square_le (inc.trans inf_le_right))

end FanoThreefolds.PanelE.GenusBound.Movable
