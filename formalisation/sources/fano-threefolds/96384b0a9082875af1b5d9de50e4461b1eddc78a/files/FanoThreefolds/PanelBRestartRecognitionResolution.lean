import FanoThreefolds.PanelBRestartRecognitionFirstExact
import StacksFrontier.RingTheory.GradedAlgebra.LiftPresentation

open MvPolynomial Matrix RingTheory.Sequence
open scoped Pointwise

namespace FanoThreefolds.PanelB
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "R" => MvPolynomial (Fin 3) k
local notation "A" => homogeneousSubmodule (Fin 7) k
local notation "B" => homogeneousSubmodule (Fin 3) k

private theorem columnMatrix_mulVec {T : Type*} [CommRing T] {l : ℕ}
    (z : Fin l → T) (t : Fin 1 → T) :
    (Matrix.of (fun (i : Fin l) (_ : Fin 1) => z i)).mulVecLin t = t 0 • z := by
  funext i
  change ∑ j : Fin 1, z i * t j = t 0 * z i
  rw [Fin.sum_univ_one,mul_comm]

/-- Exactness of the lifted homogeneous 1–5–5–1 complex before passage to
the four-parameter Artinian section. In particular the last quadratic column
is constructed on the original seven-variable coordinate ring. -/
theorem degreeFive_exact_resolution_from_ternary
    (I : Ideal S) (x : Fin 4 → A 1) (ind : LinearIndependent k x)
    (f : S →+* R) (graded : ∀ i (p:S), p ∈ A i → f p ∈ B i) (onto : Function.Surjective f)
    (kerSpan : RingHom.ker f = Ideal.span (Set.range fun i => (x i).val))
    (kerList : RingHom.ker f = Ideal.ofList [(x 0).val,(x 1).val,(x 2).val,(x 3).val])
    (weakX : IsWeaklyRegular (S ⧸ I) [(x 0).val,(x 1).val,(x 2).val,(x 3).val])
    (q : Fin 5 → A 2) (D : Matrix (Fin 5) (Fin 5) S) (degree : ∀ i j, D i j ∈ A 1)
    (gen : I=Ideal.span (Set.range fun i => (q i).val))
    (chain : ∀ j, ∑ i, D i j * (q i).val=0) (nz : ∃ i, f (q i).val≠0)
    (first : Function.Exact (D.map f).mulVecLin (Fintype.linearCombination R (fun i => f (q i).val)))
    (second : Function.Exact (LinearMap.toSpanSingleton R (Fin 5 → R) (fun i => f (q i).val)) (D.map f).mulVecLin) :
    ∃ z : Fin 5 → A 2,
      (∀ i, f (z i).val = f (q i).val) ∧
      Function.Exact D.mulVecLin (Fintype.linearCombination S (fun i => (q i).val)) ∧
      Function.Exact (LinearMap.toSpanSingleton S (Fin 5 → S) (fun i => (z i).val)) D.mulVecLin ∧
      Function.Injective (LinearMap.toSpanSingleton S (Fin 5 → S) (fun i => (z i).val)) := by
  classical
  let rs := [(x 0).val,(x 1).val,(x 2).val,(x 3).val]
  let Q := Fintype.linearCombination S (fun i => (q i).val)
  let N := LinearMap.ker Q
  let P := RingHom.ker f
  let q₀ := fun i => f (q i).val
  obtain ⟨ex,weakN,imMeet⟩ := degreeFive_lift_first_exactness I x ind f onto kerSpan weakX q D degree gen chain first
  have rangeD : LinearMap.range D.mulVecLin=N := (LinearMap.exact_iff.mp ex).symm
  have specialCycle : (D.map f).mulVec q₀=0 := (second q₀).2
    ⟨1,LinearMap.toSpanSingleton_apply_one _ _ _⟩
  obtain ⟨a,ha,hda⟩ := matrix_relation_lifts f onto D imMeet q₀ specialCycle
  let z : Fin 5 → A 2 := fun i => DirectSum.decompose A (a i) 2
  let zval := fun i => (z i).val
  have zspec (i : Fin 5) : f (z i).val=q₀ i := by
    have comm := DirectSum.coe_decompose_map (ℳ:=A) (𝒩:=B) f.toAddMonoidHom
      (fun n r h => graded n r h) 2 (a i)
    exact comm.symm.trans ((congrArg (fun g : R => (DirectSum.decompose B g 2).val) (ha i)).trans
      (DirectSum.decompose_of_mem_same B (graded 2 _ (q i).property)))
  have dz : D.mulVec zval=0 := by
    funext i
    have zero := congrArg (GradedRing.proj A 3) (congrFun hda i)
    change GradedRing.proj A 3 (∑ j,D i j*a j)=GradedRing.proj A 3 0 at zero
    rw [map_sum,map_zero] at zero
    change ∑ j,D i j*(z j).val=0
    exact (Finset.sum_congr rfl fun j _ => (DirectSum.coe_decompose_mul_add_of_left_mem A
      (j:=2) (b:=a j) (degree i j)).symm).trans zero
  let N₂ := LinearMap.ker D.mulVecLin
  let e₂ := D.mulVecLin.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ rangeD)
  have weakQ₂ : IsWeaklyRegular ((Fin 5 → S) ⧸ N₂) rs := (e₂.isWeaklyRegular_congr rs).mpr weakN
  have meet₂ : N₂ ⊓ (P • ⊤) = P • N₂ := by
    rw [show P=Ideal.ofList rs from kerList]
    exact regularList_submodule_intersection N₂ rs weakQ₂
  let Z : Matrix (Fin 5) (Fin 1) S := Matrix.of (fun (i : Fin 5) (_ : Fin 1) => zval i)
  have Zlin (t : Fin 1 → S) : Z.mulVecLin t=t 0 • zval := columnMatrix_mulVec _ t
  have sub₂ : LinearMap.range Z.mulVecLin ≤ N₂ := by
    rintro _ ⟨w,rfl⟩
    change D.mulVecLin (Z.mulVecLin w)=0
    rw [Zlin,map_smul,show D.mulVecLin zval=0 from dz,smul_zero]
  have modZ (w : Fin 5 → S) (hw : w ∈ N₂) : f ∘ w ∈ LinearMap.range (Z.map f).mulVecLin := by
    have zw : (D.map f).mulVecLin (f ∘ w)=0 := by
      funext i
      exact (f.map_mulVec D w i).symm.trans ((congrArg f (congrFun (show D.mulVec w=0 from hw) i)).trans (map_zero f))
    obtain ⟨c,hc⟩ := (second _).1 zw
    let col : Matrix (Fin 5) (Fin 1) R := Matrix.of (fun (i : Fin 5) (_ : Fin 1) => q₀ i)
    have eq : Z.map f = col := Matrix.ext fun i _ => zspec i
    let t : Fin 1 → R := fun _ => c
    refine ⟨t,?_⟩
    calc
      (Z.map f).mulVecLin t = col.mulVecLin t :=
        congrArg (fun W : Matrix (Fin 5) (Fin 1) R => W.mulVecLin t) eq
      _ = c • q₀ := columnMatrix_mulVec q₀ t
      _ = f ∘ w := hc
  have modN₂ := matrix_spans_mod_parameters f onto Z N₂ sub₂ meet₂ modZ
  rw [kerSpan] at modN₂
  have rangeZ : LinearMap.range Z.mulVecLin=N₂ := le_antisymm sub₂
    (homogeneous_matrix_range_of_generation_mod_linear Z (fun i _ => (z i).property) x N₂ modN₂)
  refine ⟨z,zspec,ex,?_,?_⟩
  · intro w
    constructor
    · intro hw
      have mem : w ∈ N₂ := hw
      rw [←rangeZ] at mem
      obtain ⟨t,eq⟩ := mem
      exact ⟨t 0,(Zlin t).symm.trans eq⟩
    · rintro ⟨t,rfl⟩
      change D.mulVecLin (t • zval)=0
      rw [map_smul,show D.mulVecLin zval=0 from dz,smul_zero]
  · obtain ⟨i,hi⟩ := nz
    have nonzero : zval i ≠ 0 := fun e => hi ((zspec i).symm.trans ((congrArg f e).trans (map_zero f)))
    intro s t he
    exact mul_right_cancel₀ nonzero (congrFun he i)

end FanoThreefolds.PanelB
