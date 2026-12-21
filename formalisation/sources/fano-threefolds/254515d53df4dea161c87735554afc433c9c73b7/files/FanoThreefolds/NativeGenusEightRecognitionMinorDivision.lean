import FanoThreefolds.NativeGenusBoundProductSyzygy
import FanoThreefolds.PanelEAnticanonicalSectionCurve

/-! The missing Plücker coordinate is a regular section. On the
primitive divisor of the pivot, the two row equations have the same
nonzero coefficient. Their corresponding minor therefore vanishes. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition
open GenusBound GenusBound.Point

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance minorTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

private theorem minor_zero [IsIntegral X] (s : X ⟶ Spec (.of k))
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (b c r t u v : globalSectionsOverField k s H) (nb : b ≠ 0)
    (hr : productMap s H c r = productMap s H b t)
    (hu : productMap s H c u = productMap s H b v) :
    productMap s H r v - productMap s H u t = 0 := by
  have h := product_syzygy s H b nb c 0 r 0 u 0 0 0 t v 0 0
    (by simp [hr]) (by simp [hu]) (by simp) (by simp)
  exact sub_eq_zero.mpr (by simpa using h.symm)

set_option maxHeartbeats 950000 in
theorem divide_minor [IsAlgClosed k] [CharZero k]
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H inv)))
    (a b c r t m u v n : globalSectionsOverField k s H) (na : a ≠ 0)
    (nb : b ∉ Submodule.span k {a})
    (hr : productMap s H c r - productMap s H b t + productMap s H a m = 0)
    (hu : productMap s H c u - productMap s H b v + productMap s H a n = 0) :
    ∃ z, productMap s H z a = productMap s H r v - productMap s H u t := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let p := Stacks.SheafOfModules.sectionsOfTop H a
  have val : p.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top H a
  have np := val.trans_ne na
  let D := zeroScheme X H (p.eval (op ⊤))
  let i := D.subschemeι
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim H ample gen p np
  let L := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme L := isInvertible_pullbackObj i H
  let q := i ≫ s
  let R := recognitionRestriction s H i
  have ker : LinearMap.ker R = Submodule.span k {a} := by
    rw [← show (show globalSectionsOverField k s H from p.eval (op ⊤)) = a from val]
    exact (anticanonicalMemberKernel s dim H anti ample p np).2
  have ra : R a = 0 := LinearMap.mem_ker.mp (ker.ge (Submodule.subset_span rfl))
  have rb : R b ≠ 0 := fun h => nb (ker.le (LinearMap.mem_ker.mpr h))
  let cmp := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso i H H
  let S := (globalSectionsOverFieldMap k q cmp.hom).hom.comp (recognitionRestriction s (H ⊗ H) i)
  have mul (x y) : S (productMap s H x y) = productMap q L (R x) (R y) := by
    rw [productMap_apply, productMap_apply]
    exact PanelB.polarizationProduct_pullbackSectionTop i H x y
  have rel (x y z) (e : productMap s H c x - productMap s H b y + productMap s H a z = 0) :
      productMap q L (R c) (R x) = productMap q L (R b) (R y) := by
    have h := congrArg S e
    rw [map_add, map_sub, mul, mul, mul, ra, map_zero, LinearMap.zero_apply,
      add_zero, map_zero] at h
    exact sub_eq_zero.mp h
  let w := productMap s H r v - productMap s H u t
  have hz : S w = 0 := by
    dsimp only [w]
    rw [map_sub, mul, mul]
    exact minor_zero q L (R b) (R c) (R r) (R t) (R u) (R v) rb (rel r t m hr) (rel u v n hu)
  have raw : pullbackSectionTop i (H ⊗ H) w = 0 := by
    apply Scheme.Modules.hom_app_injective cmp (op ⊤)
    exact hz.trans ((cmp.hom.val.app (op ⊤)).hom.map_zero).symm
  obtain ⟨_, seq⟩ := shortExact_zeroScheme_twist_of_isRegularSection X H p
    (isRegularSection_of_eval_top_ne_zero H p np) H
  have unit : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (H ⊗ H)).app ⊤ w = 0 := raw
  obtain ⟨z, hz'⟩ := Stacks.Algebraization.exists_app_eq_of_shortExact _ seq ⊤ w unit
  refine ⟨z, ?_⟩
  rw [productMap_apply]
  exact (congrArg (PanelB.polarizationProduct H z) val.symm).trans
    ((PanelB.polarizationProduct_section_arrow H p z).symm.trans hz')


end FanoThreefolds.PanelE.GenusEightRecognition
