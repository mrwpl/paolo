import FanoThreefolds.PanelBRestartRecognitionAmbientRegular
import FanoThreefolds.PanelBRestartRecognitionSpecializeMatrix
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open MvPolynomial Matrix RingTheory.Sequence
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "A" => homogeneousSubmodule (Fin 7) k

/-- Exactness of the first lifted matrix already follows from exactness at the
first specialized module. The kernel remains regular along the four parameters
and the image has the intersection identity needed to lift the next syzygy. -/
theorem degreeFive_lift_first_exactness
    {R : Type v} [CommRing R] (I : Ideal S) (x : Fin 4 → A 1) (ind : LinearIndependent k x)
    (f : S →+* R) (onto : Function.Surjective f)
    (kerSpan : RingHom.ker f = Ideal.span (Set.range fun i => (x i).val))
    (weakX : IsWeaklyRegular (S ⧸ I) [(x 0).val,(x 1).val,(x 2).val,(x 3).val])
    (q : Fin 5 → A 2) (D : Matrix (Fin 5) (Fin 5) S) (degree : ∀ i j, D i j ∈ A 1)
    (gen : I = Ideal.span (Set.range fun i => (q i).val))
    (chain : ∀ j, ∑ i, D i j * (q i).val = 0)
    (first : Function.Exact (D.map f).mulVecLin (Fintype.linearCombination R (fun i => f (q i).val))) :
    let Q := Fintype.linearCombination S fun i => (q i).val
    Function.Exact D.mulVecLin Q ∧
      IsWeaklyRegular Q.ker [(x 0).val,(x 1).val,(x 2).val,(x 3).val] ∧
      D.mulVecLin.range ⊓ (RingHom.ker f • ⊤) = RingHom.ker f • D.mulVecLin.range := by
  classical
  intro Q
  let rs := [(x 0).val,(x 1).val,(x 2).val,(x 3).val]
  let N := LinearMap.ker Q
  let P := RingHom.ker f
  have kerList : P = Ideal.ofList rs := by
    apply kerSpan.trans
    change Ideal.span (Set.range fun i => (x i).val) =
      Ideal.span {a | a ∈ List.ofFn fun i => (x i).val}
    apply congrArg Ideal.span
    exact Set.ext fun _ => List.mem_ofFn.symm
  have rangeQ : LinearMap.range Q = I :=
    (Fintype.range_linearCombination S (fun i => (q i).val)).trans gen.symm
  have weakI : IsWeaklyRegular I rs :=
    regularList_on_submodule I rs (degreeFive_ambient_parameters_regular x ind) weakX
  let e := Q.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ rangeQ)
  have weakQuot : IsWeaklyRegular ((Fin 5 → S) ⧸ N) rs := (e.isWeaklyRegular_congr rs).mpr weakI
  have meet : N ⊓ (P • ⊤) = P • N := by
    rw [kerList]
    exact regularList_submodule_intersection N rs weakQuot
  have chain' : Q.comp D.mulVecLin = 0 := by
    apply (Pi.basisFun S (Fin 5)).ext
    intro j
    change Q (D.mulVec (Pi.basisFun S (Fin 5) j)) = 0
    rw [Pi.basisFun_apply,D.mulVec_single_one]
    exact chain j
  have sub : LinearMap.range D.mulVecLin ≤ N := by
    rintro _ ⟨w,rfl⟩
    exact LinearMap.congr_fun chain' w
  have spec (w : Fin 5 → S) (hw : w ∈ N) : f ∘ w ∈ LinearMap.range (D.map f).mulVecLin := by
    apply (first _).1
    have h : f (∑ i,w i * (q i).val) = f 0 := congrArg f (show Q w=0 from hw)
    simpa only [Fintype.linearCombination_apply,Function.comp_apply,smul_eq_mul,map_sum,map_mul,map_zero] using h
  have modN := matrix_spans_mod_parameters f onto D N sub meet spec
  rw [kerSpan] at modN
  have rangeD : LinearMap.range D.mulVecLin = N :=
    le_antisymm sub (homogeneous_matrix_range_of_generation_mod_linear D degree x N modN)
  refine ⟨LinearMap.exact_iff.mpr rangeD.symm,?_,?_⟩
  · exact regularList_on_submodule N rs (degreeFive_free_parameters_regular x ind 5) weakQuot
  · rw [rangeD]
    exact meet

end FanoThreefolds.PanelB
