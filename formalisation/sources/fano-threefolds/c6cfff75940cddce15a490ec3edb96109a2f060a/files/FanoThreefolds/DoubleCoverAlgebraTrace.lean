module
public import MMP.AlgebraicGeometry.Morphisms.FiniteCoverTrace
import all MMP.AlgebraicGeometry.Morphisms.FiniteCoverTrace
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.GenericRank
public import Mathlib.RingTheory.Trace.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite MMP.Mori
open MMP.Proofs.lem_km2c_finite_trace_splitting
open MMP.Proofs.lem_km2c_trace_regular

universe u
namespace FanoThreefolds

/-- Two trace-free elements in a quadratic field extension have a scalar product.
The scalar here is their normalized trace, so the formula extends to regular sections. -/
theorem quadraticTraceFree_product {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] (htwo : (2 : K) ≠ 0) (x y : L)
    (hx : Algebra.trace K L x = 0) (hy : Algebra.trace K L y = 0) :
    algebraMap K L ((2 : K)⁻¹ * Algebra.trace K L (x*y)) = x*y := by
  let T : L →ₗ[K] L := (Algebra.linearMap K L).comp ((2 : K)⁻¹ • Algebra.trace K L)
  have scalar (a : K) : T (algebraMap K L a) = algebraMap K L a := by
    change algebraMap K L ((2 : K)⁻¹ * Algebra.trace K L (algebraMap K L a)) = _
    rw [Algebra.trace_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two]
    simp [nsmul_eq_mul, ← mul_assoc, htwo]
  have sq (z : L) (hz : Algebra.trace K L z = 0) : T (z^2) = z^2 := by
    have e := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm K z
    rw [hz, zero_smul, zero_sub, ← map_neg] at e
    rw [e, scalar]
  have hs := sq (x+y) (by rw [map_add, hx, hy, zero_add])
  have expand : (x+y)^2 = x^2+(x*y+x*y)+y^2 := by ring
  rw [expand, map_add, map_add, map_add, sq _ hx, sq _ hy] at hs
  have h2L : (2 : L) ≠ 0 := by
    have hmap : algebraMap K L (2 : K) ≠ algebraMap K L 0 := (algebraMap K L).injective.ne htwo
    simpa only [map_ofNat, map_zero] using hmap
  change T (x*y) = x*y
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (T (x*y)-x*y)*(2:L) = 0 by linear_combination hs)).resolve_right h2L

/-- The actual normalized field trace, extended on every open by regularity over a normal base. -/
noncomputable def doubleCoverTrace {k : Type u} [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) (f : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant f]
    [IsFinite f] [IsNormal S] :
    (Scheme.Modules.pushforward f).obj (_root_.SheafOfModules.unit X.ringCatSheaf) ⟶
      _root_.SheafOfModules.unit S.ringCatSheaf := by
  let hu := isUnit_finiteDegree p f
  refine ⟨{ app := ?_, naturality := ?_ }⟩
  · intro U
    let A : ModuleCat.{u} (S.ringCatSheaf.obj.obj U) :=
      ((Scheme.Modules.pushforward f).obj (_root_.SheafOfModules.unit X.ringCatSheaf)).val.obj U
    let O : ModuleCat.{u} (S.ringCatSheaf.obj.obj U) :=
      (_root_.SheafOfModules.unit S.ringCatSheaf).val.obj U
    exact ConcreteCategory.ofHom (X := A) (Y := O)
      { toFun := traceSection f hu U.unop
        map_add' := traceSection_add f hu U.unop
        map_smul' := traceSection_mul f hu U.unop }
  · intro U V i
    ext a
    exact traceSection_map f hu i.unop a

theorem doubleCoverTrace_retracts {k : Type u} [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) (f : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant f]
    [IsFinite f] [IsNormal S] :
    _root_.SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫ doubleCoverTrace p f = 𝟙 _ := by
  ext U : 3
  exact LinearMap.ext (traceSection_app f (isUnit_finiteDegree p f) U.unop)

private theorem genericRankTwo {S X : Scheme.{u}} (f : X ⟶ S) [IsIntegral X] [IsIntegral S]
    [IsFinite f] [IsDominant f] [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2] :
    finiteDegree f = 2 := by
  letI := functionFieldMapAlgebra f
  have maps : algebraMap S.functionField X.functionField = dominantFunctionFieldMap f :=
    (congrArg CommRingCat.Hom.hom
      (stalkMap_cast_target f (genericPoint X) (map_genericPoint_of_isDominant f))).symm
  exact (degreeOver_eq_finrank f maps).symm.trans
    (Stacks.Morphisms.eq_degreeOver_of_isFiniteLocallyFreeOfRank f 2).symm

/-- The product of two sections of the trace-zero line lies in the unit summand even at branch points. -/
theorem doubleCoverTrace_kernel_product {k : Type u} [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : S ⟶ Spec (.of k)) (f : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant f]
    [IsFinite f] [IsNormal S] [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2]
    (U : S.Opens) (x y : Γ(X, f ⁻¹ᵁ U))
    (hx : (doubleCoverTrace p f).val.app (op U) x = 0)
    (hy : (doubleCoverTrace p f).val.app (op U) y = 0) :
    x*y = f.app U ((doubleCoverTrace p f).val.app (op U) (x*y)) := by
  let hu := isUnit_finiteDegree p f
  have deg := genericRankTwo f
  letI := functionFieldMapAlgebra f
  letI : Algebra.IsQuadraticExtension S.functionField X.functionField := ⟨deg⟩
  have htwo : (2 : S.functionField) ≠ 0 := by
    simpa only [deg, Nat.cast_ofNat] using natCast_finiteDegree_ne_zero f hu
  apply eq_of_germToFunctionField_eq
  intro hV
  letI : Nonempty U := ⟨⟨f hV.some.val, hV.some.property⟩⟩
  let g := X.germToFunctionField (f ⁻¹ᵁ U)
  have trace0 (z : Γ(X, f ⁻¹ᵁ U)) (h : (doubleCoverTrace p f).val.app (op U) z = 0) :
      Algebra.trace S.functionField X.functionField (g z) = 0 := by
    have h' := germToFunctionField_traceSection f hu U z
    change traceSection f hu U z = 0 at h
    rw [h, map_zero, deg, Nat.cast_ofNat] at h'
    exact (mul_eq_zero.mp h'.symm).resolve_left (inv_ne_zero htwo)
  change g (x*y) = g (f.app U (traceSection f hu U (x*y)))
  rw [← functionFieldMap_germToFunctionField, germToFunctionField_traceSection, deg, Nat.cast_ofNat,
    map_mul]
  exact (quadraticTraceFree_product htwo (g x) (g y) (trace0 x hx) (trace0 y hy)).symm

end FanoThreefolds
end
