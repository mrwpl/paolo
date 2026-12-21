import FanoThreefolds.NativeGenusBoundScrollMonomials
import FanoThreefolds.NativeGenusBoundScrollRestriction
import FanoThreefolds.NativeGenusBoundScrollSyzygy

/-! In volumes thirty and thirty-two the squares of the double-conic
sections have too small a dimension to support the primitive products. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)
open FanoThreefolds.PanelG.RegularCut (cutTwist)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point Products

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
@[instance_reducible] noncomputable local instance scrollObstructionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Z : Scheme.{u}}

set_option maxHeartbeats 500000 in
private theorem scroll_bounds [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (a : X.picardGroup) (prim : ProductIdentity (productMap q (picardRep a)))
    (R : globalSectionsOverField k q (picardRep a) →ₗ[k] Polynomial k)
    (T : globalSectionsOverField k q (picardRep a ⊗ picardRep a) →ₗ[k] Polynomial k)
    (full : LinearMap.range R = scrollSpace k 3 3)
    (mul : ∀ x y, T (productMap q (picardRep a) x y) = R x * R y) :
    32 ≤ sections q ((2 : ℤ) • a) ∧
      (sections q a = 10 → 36 ≤ sections q ((2 : ℤ) • a)) := by
  let M := picardRep a
  let N := M ⊗ M
  letI iM : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep a
  letI iN : Stacks.Ample.IsInvertibleModule X N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q N
  letI := finiteDimensional_globalSectionsOverField k q M
  letI := finiteDimensional_globalSectionsOverField k q N
  have cm : pointLineClass M = a := picardClass_picardRep a
  have cn : pointLineClass N = (2 : ℤ) • a := by
    rw [two_zsmul,← cm]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M iM iM
  have first : sections q a = (Module.finrank k (globalSectionsOverField k q M) : ℤ) :=
    (congrArg (sections q) cm.symm).trans (sections_global q M iM)
  have second : sections q ((2 : ℤ) • a) =
      (Module.finrank k (globalSectionsOverField k q N) : ℤ) :=
    (congrArg (sections q) cn.symm).trans (sections_global q N iN)
  rw [first,second]
  constructor
  · have low : 32 ≤ Module.finrank k (globalSectionsOverField k q N) :=
      scroll_wedge_bound prim R T full.ge mul
    omega
  · intro h
    have dim : Module.finrank k (globalSectionsOverField k q M) = 10 := by omega
    have low : 36 ≤ Module.finrank k (globalSectionsOverField k q N) :=
      scroll_ten_bound (productMap_comm q M) (productMap_cancel q M) prim
        (product_syzygy q M) R T full mul dim
    omega

set_option maxHeartbeats 550000 in
private theorem restricted_bounds [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (a : X.picardGroup) (prim : ProductIdentity (productMap q (picardRep a)))
    (j : Z ⟶ X) (onto : Function.Surjective (recognitionRestriction q (picardRep a) j))
    (p : Z ⟶ (standard k).subscheme) (r : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (sq : IsPullback p r ((standard k).subschemeι ≫ projToSpecCoeff k 2) (projToSpecCoeff k 1))
    (base : j ≫ q = p ≫ (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (cl : schemePullbackClassHom j a = pointLineClass (scrollBundle p r))
    (rank : sections (j ≫ q) (schemePullbackClassHom j a) = 9) :
    32 ≤ sections q ((2 : ℤ) • a) ∧
      (sections q a = 10 → 36 ≤ sections q ((2 : ℤ) • a)) := by
  let M := picardRep a
  let P := (Scheme.Modules.pullback j).obj M
  let N := scrollBundle p r
  letI iM : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep a
  letI iP : Stacks.Ample.IsInvertibleModule Z P := isInvertible_pullbackObj j M
  letI iN : Stacks.Ample.IsInvertibleModule Z N := inferInstanceAs
    (Stacks.Ample.IsInvertibleModule Z (scrollBundle p r))
  have cm : pointLineClass M = a := picardClass_picardRep a
  have cp : schemePullbackClassHom j (pointLineClass M) = pointLineClass P :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j M P _ _ (Iso.refl _)
  have c : pointLineClass P = pointLineClass N :=
    cp.symm.trans ((congrArg (schemePullbackClassHom j) cm).trans cl)
  obtain ⟨e⟩ := (Z.picardClass_eq_iff P N _ _).mp c
  have dim : (Module.finrank k (globalSectionsOverField k (j ≫ q) N) : ℤ) = 9 :=
    (sections_global (j ≫ q) N iN).symm.trans
      ((congrArg (sections (j ≫ q)) cl.symm).trans rank)
  obtain ⟨R,T,full,pair⟩ := scroll_monomials (j ≫ q) p r sq base
    (by exact_mod_cast dim)
  obtain ⟨u,v,sur,mul⟩ := scroll_product_transfer q j M N e onto
  refine scroll_bounds q a prim (R.comp u) (T.comp v)
    ((LinearMap.range_comp_of_range_eq_top R (LinearMap.range_eq_top.mpr sur)).trans full) ?_
  intro x y
  exact (congrArg T (mul x y)).trans (pair (u x) (u y))

private theorem negative_twice {G : Type*} [AddCommGroup G] (x y : G) :
    x - (2 : ℤ) • y = x + (2 : ℤ) • (-y) := by
  rw [smul_neg,sub_eq_add_neg]

/-- The geometric exceptional product with its two ruling classes
rules out the ample case in the whole high-volume range. -/
theorem AmpleConicData.obstruction
    {q : X ⟶ Spec (.of k)} [vx : IsProjectiveVariety k q] [Smooth q] [IsProper q]
    {dx : topologicalKrullDim X = 3} {D : X.IdealSheafData} [IsEffectiveCartierDivisor D]
    {H : X.picardGroup} {v : ℤ} (h : AmpleConicData q dx D H v) (low : 18 ≤ v)
    (p : D.subscheme ⟶ (standard k).subscheme)
    (r : D.subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (sq : IsPullback p r ((standard k).subschemeι ≫ projToSpecCoeff k 2) (projToSpecCoeff k 1))
    (base : D.subschemeι ≫ q = p ≫ (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (rh : schemePullbackClassHom D.subschemeι H =
      schemePullbackClassHom p (pointLineClass (cutTwist (standard k).subschemeι 1)))
    (re : -(schemePullbackClassHom D.subschemeι (picardClass D)) =
      schemePullbackClassHom r (pointLineClass (twistOne k 1))) : False := by
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  let B := H - (2 : ℤ) • picardClass D
  have pair := h.volume_pair low
  obtain ⟨one,two,rank,onto⟩ := h.double_restriction pair
  have prim : ProductIdentity (productMap q (picardRep B)) := (h.products 2).1
  have cl : schemePullbackClassHom D.subschemeι B = pointLineClass (scrollBundle p r) := by
    dsimp only [B]
    rw [map_sub,map_zsmul,negative_twice,rh,re,scrollBundle_class]
  obtain ⟨a,b⟩ := restricted_bounds q B prim D.subschemeι onto p r sq base cl rank
  change 2 * sections q B = v-12 at one
  change 2 * sections q ((2 : ℤ) • B) = 5*v-90 at two
  rcases pair with eq|eq
  · omega
  · have c := b (by omega)
    omega

end FanoThreefolds.PanelE.GenusBound.Conic
