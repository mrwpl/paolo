import FanoThreefolds.NativeGenusBoundDomainPicard
import FanoThreefolds.NativeGenusBoundFirstProductBound

/-! The entire space of sections on the image pulls back to a
subsystem of the primitive system, compatibly with all products. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Module TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Ratio
open Point Products LowGenus

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance imageSystemTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    {V : Type v} [AddCommGroup V] [Module k V]
    {W : Type w} [AddCommGroup W] [Module k W]

theorem dominant_restriction (q : Z ⟶ Spec (.of k)) [IsIntegral Z]
    (g : X ⟶ Z) [IsDominant g] (M : Z.Modules) [Stacks.Ample.IsInvertibleModule Z M] :
    Function.Injective (recognitionRestriction q M g) := by
  let r := recognitionRestriction q M g
  apply (injective_iff_map_eq_zero r).mpr
  intro y hy
  by_contra ne
  have nonempty := nonempty_nonvanishingLocus_of_ne_zero (X := Z) M y ne
  rw [nonvanishingLocus_sectionsOfTop_eq] at nonempty
  obtain ⟨x,hx⟩ := g.denseRange.exists_mem_open (nonvanishingOpen Z M y).isOpen nonempty
  have here : x ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj M)
      (pullbackGlobalSections g M y) := by
    change x ∈ nonvanishingOpen X ((Scheme.Modules.pullback g).obj M) (pullbackGlobalSections g M y)
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact hx
  have zero : pullbackGlobalSections g M y = 0 :=
    (pullbackGlobalSections_eq_pullbackSectionTop g M y).trans hy
  rw [zero,Stacks.Ample.nonvanishingLocus_zero] at here
  exact here

private theorem iso_on_sections (s : X ⟶ Spec (.of k)) {M N : X.Modules} (e : M ≅ N) :
    Function.Bijective (globalSectionsOverFieldMap k s e.hom).hom := by
  refine ⟨fun _ _ h => Scheme.Modules.hom_app_injective e (op ⊤) h,?_⟩
  intro y
  exact ⟨e.inv.val.app (op ⊤) y,
    congrArg (fun g : N ⟶ N => g.val.app (op ⊤) y) e.inv_hom_id⟩

set_option maxHeartbeats 450000 in
private theorem dominant_products (q : Z ⟶ Spec (.of k)) [IsIntegral Z]
    (g : X ⟶ Z) [IsDominant g] (M : Z.Modules) [Stacks.Ample.IsInvertibleModule Z M]
    (t : X ⟶ Spec (.of k)) (face : g ≫ q = t) :
    let P := (Scheme.Modules.pullback g).obj M
    letI := isInvertible_pullbackObj g M
    ∃ R : globalSectionsOverField k q M →ₗ[k] globalSectionsOverField k t P,
    ∃ T : globalSectionsOverField k q (M ⊗ M) →ₗ[k] globalSectionsOverField k t (P ⊗ P),
      Function.Injective R ∧ Function.Injective T ∧
      ∀ x y, T (productMap q M x y) = productMap t P (R x) (R y) := by
  subst t
  let P := (Scheme.Modules.pullback g).obj M
  letI : Stacks.Ample.IsInvertibleModule X P := isInvertible_pullbackObj g M
  let L : Z.Modules := Scheme.Modules.tensorObj M M
  letI : Stacks.Ample.IsInvertibleModule Z L :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Z (Scheme.Modules.tensorObj M M))
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso g M M
  let T := (globalSectionsOverFieldMap k (g ≫ q) c.hom).hom.comp (recognitionRestriction q L g)
  refine ⟨recognitionRestriction q M g,T,dominant_restriction q g M,
    (iso_on_sections (g ≫ q) c).1.comp (dominant_restriction q g L),?_⟩
  intro x y
  rw [productMap_apply,productMap_apply]
  exact PanelB.polarizationProduct_pullbackSectionTop g M x y

variable (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]

theorem domain_restriction (U : Y.Opens)
    (big : ∀ y : Y, y ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y))
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] :
    Function.Bijective (recognitionRestriction s H U.ι) := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  have h : (⇑(recognitionRestriction s H U.ι)) = pullbackGlobalSections U.ι H :=
    funext fun x => (pullbackGlobalSections_eq_pullbackSectionTop U.ι H x).symm
  rw [h]
  exact residualBigOpen_sections s U big H

set_option maxHeartbeats 450000 in
private theorem domain_products (U : Y.Opens)
    (big : ∀ y : Y, y ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y))
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H] :
    let G := (Scheme.Modules.pullback U.ι).obj H
    letI := isInvertible_pullbackObj U.ι H
    ∃ E : globalSectionsOverField k s H ≃ₗ[k] globalSectionsOverField k (U.ι ≫ s) G,
    ∃ F : globalSectionsOverField k s (H ⊗ H) ≃ₗ[k] globalSectionsOverField k (U.ι ≫ s) (G ⊗ G),
      ∀ x y, F (productMap s H x y) = productMap (U.ι ≫ s) G (E x) (E y) := by
  let G := (Scheme.Modules.pullback U.ι).obj H
  letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj U.ι H
  let L : Y.Modules := Scheme.Modules.tensorObj H H
  letI : Stacks.Ample.IsInvertibleModule Y L :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule Y (Scheme.Modules.tensorObj H H))
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso U.ι H H
  let E := LinearEquiv.ofBijective (recognitionRestriction s H U.ι) (domain_restriction s U big H)
  let F := LinearEquiv.ofBijective
    ((globalSectionsOverFieldMap k (U.ι ≫ s) c.hom).hom.comp (recognitionRestriction s L U.ι))
    ((iso_on_sections (U.ι ≫ s) c).comp (domain_restriction s U big L))
  refine ⟨E,F,?_⟩
  intro x y
  rw [productMap_apply,productMap_apply]
  exact PanelB.polarizationProduct_pullbackSectionTop U.ι H x y

variable [IsAlgClosed k] [CharZero k] (dy : topologicalKrullDim Y = 3)

set_option maxHeartbeats 550000 in
theorem image_realized (U : Y.Opens)
    (big : ∀ y : Y, y ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton y))
    (q : Z ⟶ Spec (.of k)) [IsIntegral Z] (g : U.toScheme ⟶ Z) [IsDominant g]
    (face : g ≫ q = U.ι ≫ s) (L : Z.Modules) [Stacks.Ample.IsInvertibleModule Z L]
    (p : (Scheme.Modules.pullback g).obj L ≅
      (Scheme.Modules.pullback U.ι).obj (sheafDual (canonicalBundle s))) :
    Realized s dy (productMap q L) := by
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  let G := (Scheme.Modules.pullback U.ι).obj H
  let P := (Scheme.Modules.pullback g).obj L
  letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj U.ι H
  letI : Stacks.Ample.IsInvertibleModule U.toScheme P := isInvertible_pullbackObj g L
  obtain ⟨R,T,iR,iT,prod⟩ := dominant_products q g L (U.ι ≫ s) face
  obtain ⟨B,C,iB,iC,_,mul⟩ := mono_products (U.ι ≫ s) P G p.hom
  obtain ⟨E,F,eq⟩ := domain_products s U big H
  let J := E.symm.toLinearMap.comp (B.comp R)
  let K := F.symm.toLinearMap.comp (C.comp T)
  refine ⟨J,K,E.symm.injective.comp (iB.comp iR),F.symm.injective.comp (iC.comp iT),?_⟩
  have value (x) : E (J x) = B (R x) := E.apply_symm_apply _
  intro x y
  apply F.injective
  have square : F (K (productMap q L x y)) = C (T (productMap q L x y)) := F.apply_symm_apply _
  have lhs := square.trans ((congrArg C (prod x y)).trans (mul (R x) (R y)))
  have rhs := (eq (J x) (J y)).trans
    (congrArg₂ (fun a b => productMap (U.ι ≫ s) G a b) (value x) (value y))
  exact lhs.trans rhs.symm

private theorem original_identity {d : ℤ} (v : AtVolume s dy d) :
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    ProductIdentity (productMap s (sheafDual (canonicalBundle s))) := by
  classical
  let H : Y.Modules := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dy
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  refine product_identity (productMap s H) (productMap_comm s H) (productMap_cancel s H) ?_
  intro a b c t an eq
  by_contra! outside
  let T : Finset (globalSectionsOverField k s H) := {c,t}
  have avoids (z) (hz : z ∈ T) : z ∉ Submodule.span k {a} := by
    change z ∈ insert c {t} at hz
    rcases Finset.mem_insert.mp hz with first | second
    · rw [first]
      exact outside.1
    · rw [Finset.mem_singleton.mp second]
      exact outside.2
  obtain ⟨gen,_⟩ := intrinsic_numbers s dy v.1 v.2.1 v.2.2.1
  obtain ⟨y,_,on,off⟩ := primitiveMember_closedPoint_avoid_sections s dy H (Iso.refl H)
    v.1 gen a an T avoids
  have same := (productMap_locus s H a b).symm.trans
    ((congrArg (Stacks.Ample.nonvanishingLocus (H ⊗ H)) eq).trans (productMap_locus s H c t))
  have both : y ∈ Stacks.Ample.nonvanishingLocus H a ∩ Stacks.Ample.nonvanishingLocus H b :=
    same.symm.subset ⟨off c (by simp [T]),off t (by simp [T])⟩
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H a y).mp both.1 on

theorem realized_identity {d : ℤ} (v : AtVolume s dy d) (μ : V →ₗ[k] V →ₗ[k] W)
    (real : Realized s dy μ) : ProductIdentity μ := by
  obtain ⟨R,T,iR,_,prod⟩ := real
  obtain ⟨π,hπ⟩ := R.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr iR)
  intro a b c t eq L
  have left (x : V) : π (R x) = x := LinearMap.congr_fun hπ x
  have h := original_identity s dy v (R a) (R b) (R c) (R t)
    ((prod a b).symm.trans ((congrArg T eq).trans (prod c t))) (L.comp π)
  simpa only [LinearMap.comp_apply,left] using h

variable [FiniteDimensional k V] [FiniteDimensional k W]

/-- The lower bound applies to all products, and to the products
remaining after projecting away from any subvariety. -/
theorem realized_bounds {n : ℕ} (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (μ : V →ₗ[k] V →ₗ[k] W) (real : Realized s dy μ) (size : 6 ≤ finrank k V) :
    4 * finrank k V ≤ finrank k W + 5 ∧
    ∀ U : Submodule k V, 6 ≤ finrank k U → 4 * finrank k U ≤ finrank k (pairSpace μ U) + 5 := by
  have prim := realized_identity s dy v μ real
  exact ⟨first_bound s dy v large μ prim real size,
    fun U h => first_bound s dy v large (subproducts μ U)
      (subproducts_identity μ U prim) (subproducts_realized s dy μ U real) h⟩

end FanoThreefolds.PanelE.GenusBound.Ratio
