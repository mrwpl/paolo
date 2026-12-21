import FanoThreefolds.NativeGenusBoundConicMaximal
import FanoThreefolds.NativeGenusBoundAmpleConicVolume
import FanoThreefolds.NativeGenusBoundPlaneProductMap

/-! Double- and triple-conic systems in volumes thirty and thirty-two.
The nef square of the double system detects the first empty system.
The bound on a residual pencil controls the other case. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open FanoThreefolds.PanelB (polarizationProduct)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance scrollRestrictionImageTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Z : Scheme.{u}}

private theorem triple_sub {G : Type*} [AddCommGroup G] (H E : G) :
    H - (2 : ℤ) • E - E = H - (3 : ℤ) • E := by
  rw [show (3 : ℤ) = 2 + 1 by decide,add_smul,one_smul,← sub_sub]

variable {q : X ⟶ Spec (.of k)} [vx : IsProjectiveVariety k q] [Smooth q] [IsProper q]
  {dx : topologicalKrullDim X = 3} {D : X.IdealSheafData} [IsEffectiveCartierDivisor D]
  {H : X.picardGroup} {v : ℤ}

theorem AmpleConicData.triple_intersection (h : AmpleConicData q dx D H v) :
    let E := picardClass D
    let B := H - (2 : ℤ) • E
    picardIntersection k q (𝟙 X) 3 dx.le ![H-(3 : ℤ) • E,B,B] = v-32 := by
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  let E := picardClass D
  have t (r : ℤ) : H-r • E = (1 : ℤ) • H-r • E :=
    congrArg (· - r • E) (one_smul ℤ H).symm
  refine Eq.trans (congrArg₂ (fun x y => P ![x,y,y]) (t 3) (t 2))
    ((h.cubic.2 1 3 1 2 1 2).trans ?_)
  ring

theorem AmpleConicData.triple_bound (h : AmpleConicData q dx D H v)
    (pair : v = 30 ∨ v = 32) :
    2 * sections q (H - (3 : ℤ) • picardClass D) ≤ v-30 := by
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  let E := picardClass D
  have small : sections q (H - (3 : ℤ) • E) < 2 := by
    by_contra! pencil
    have b := h.cube_bound 3 (h.pencils 3 pencil)
    norm_num at b
    omega
  have empty : v = 30 → sections q (H - (3 : ℤ) • E) ≤ 0 := by
    intro thirty
    by_contra! pos
    have nef := h.multiplicity_nef 2 (by norm_num; omega)
    have n := nef_square_effective q vx dx (H - (3 : ℤ) • E) (H - (2 : ℤ) • E) pos nef
    have contradiction : 0 ≤ v-32 := n.trans_eq h.triple_intersection
    omega
  change 2 * sections q (H - (3 : ℤ) • E) ≤ v-30
  rcases pair with thirty | thirtyTwo
  · have z := empty thirty
    omega
  · omega

/-- The actual restrictions onto the exceptional scroll are surjective
and the three section dimensions are determined. -/
theorem AmpleConicData.double_restriction [IsAlgClosed k] [CharZero k]
    (h : AmpleConicData q dx D H v) (pair : v = 30 ∨ v = 32) :
    let B := H - (2 : ℤ) • picardClass D
    2 * sections q B = v-12 ∧
    2 * sections q ((2 : ℤ) • B) = 5*v-90 ∧
    sections (D.subschemeι ≫ q) (schemePullbackClassHom D.subschemeι B) = 9 ∧
    Function.Surjective (recognitionRestriction q (picardRep B) D.subschemeι) := by
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  let B := H - (2 : ℤ) • picardClass D
  obtain ⟨one,two,cut,_⟩ := h.two_ranks 2 (by norm_num; omega)
  simp only [Nat.cast_ofNat] at one two cut
  have b : 2 * sections q B = v-12 := one.trans (by ring)
  have b₂ : 2 * sections q ((2 : ℤ) • B) = 5*v-90 := two.trans (by ring)
  have d : sections (D.subschemeι ≫ q) (schemePullbackClassHom D.subschemeι B) = 9 :=
    cut.trans (by norm_num)
  refine ⟨b,b₂,d,?_⟩
  let M := picardRep B
  letI inv : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep B
  have cls : pointLineClass M = B := picardClass_picardRep B
  have drop : B - picardClass D = H - (3 : ℤ) • picardClass D := triple_sub H (picardClass D)
  apply restriction_surjective q M D
  rw [cls,d,drop]
  have upper := h.triple_bound pair
  omega

set_option maxHeartbeats 500000 in
/-- Pull the two section systems to a chosen model of the restricted line
bundle. The operation on the square uses the same isomorphism twice. -/
theorem scroll_product_transfer (s : X ⟶ Spec (.of k)) (j : Z ⟶ X)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (N : Z.Modules) [Stacks.Ample.IsInvertibleModule Z N]
    (e : (Scheme.Modules.pullback j).obj M ≅ N)
    (onto : Function.Surjective (recognitionRestriction s M j)) :
    ∃ r : globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k (j ≫ s) N,
    ∃ t : globalSectionsOverField k s (M ⊗ M) →ₗ[k] globalSectionsOverField k (j ≫ s) (N ⊗ N),
      Function.Surjective r ∧
      ∀ x y, t (productMap s M x y) = productMap (j ≫ s) N (r x) (r y) := by
  let c := Stacks.AlgebraicGeometry.ModuleLimits.pullbackTensorIso j M M
  let u := (globalSectionsOverFieldMap k (j ≫ s) e.hom).hom
  let r := u.comp (recognitionRestriction s M j)
  let t := (globalSectionsOverFieldMap k (j ≫ s) (c ≪≫ (e ⊗ᵢ e)).hom).hom.comp
    (recognitionRestriction s (M ⊗ M) j)
  refine ⟨r,t,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := onto (e.inv.val.app (op ⊤) y)
    refine ⟨x,(congrArg u hx).trans ?_⟩
    exact congrArg (fun g : N ⟶ N => g.val.app (op ⊤) y) e.inv_hom_id
  · intro x y
    rw [productMap_apply,productMap_apply]
    have hc : c.hom.app ⊤ (pullbackSectionTop j (M ⊗ M) (polarizationProduct M x y)) =
        polarizationProduct ((Scheme.Modules.pullback j).obj M)
          (pullbackSectionTop j M x) (pullbackSectionTop j M y) :=
      PanelB.polarizationProduct_pullbackSectionTop j M x y
    exact (congrArg ((e ⊗ᵢ e).hom.app ⊤) hc).trans
      (Stacks.SheafOfModules.tensorSections_tensorMapAt Z.sheaf.obj Z.ringCatSheaf.property
        (op ⊤) _ N _ N e.hom e.hom (pullbackSectionTop j M x) (pullbackSectionTop j M y))

end FanoThreefolds.PanelE.GenusBound.Conic
