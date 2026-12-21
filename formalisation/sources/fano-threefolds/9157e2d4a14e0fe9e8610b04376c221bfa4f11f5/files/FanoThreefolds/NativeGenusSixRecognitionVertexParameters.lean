import FanoThreefolds.NativeGenusSixRecognitionVertexIntersection
import Mathlib.RingTheory.MvPolynomial.Ideal
import StacksFrontier.RingTheory.Koszul.FlatBaseChange
import StacksFrontier.RingTheory.MvPolynomial.VariablesRegular
import StacksFrontier.RingTheory.Sequence.Regular.Basic

/-! Seven linear parameters for the affine Plücker ring. Their common
zero scheme on the cone is supported at the origin. -/

open MvPolynomial RingTheory.Sequence

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition.ConeVertex
open PanelB.Plucker PanelB.ArtinianModel

variable (k : Type u) [Field k]
local notation "S" => MvPolynomial (Fin 10) k
local notation "T" => MvPolynomial (Fin 3) k

noncomputable def parameters : Fin 7 → S :=
  ![X 0 + X 8,X 3,X 4 + X 2,X 5,X 6 + X 1,X 7 + X 8,X 9]

noncomputable def parameterList : List S := List.ofFn (parameters k)

theorem sequence_length : (parameterList k).length = 7 := List.length_ofFn

set_option maxHeartbeats 650000 in
theorem sequence_regular : IsWeaklyRegular S (parameterList k) := by
  let f : S →ₐ[k] S := aeval ![X 0 + X 8,X 3,X 4 + X 2,X 5,X 6 + X 1,X 7 + X 8,X 9,
    X 8,X 1,X 2]
  let g : S →ₐ[k] S := aeval ![X 0 - X 7,X 8,X 9,X 1,X 2 - X 9,X 3,X 4 - X 8,X 5 - X 7,
    X 7,X 6]
  have fg : f.comp g = AlgHom.id k S := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f,g]
  have gf : g.comp f = AlgHom.id k S := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [f,g]
  let e := AlgEquiv.ofAlgHom f g fg gf
  let l := List.ofFn (X : Fin 10 → S)
  have reg : IsWeaklyRegular S (l.take 7) :=
    ((isWeaklyRegular_append_iff S (l.take 7) (l.drop 7)).mp
      (by simpa only [List.take_append_drop] using MvPolynomial.isWeaklyRegular_ofFn_X (R := k) 9)).1
  have act : (l.take 7).map e.toRingEquiv = parameterList k := by
    change [f (X 0),f (X 1),f (X 2),f (X 3),f (X 4),f (X 5),f (X 6)] =
      [parameters k 0,parameters k 1,parameters k 2,parameters k 3,parameters k 4,
        parameters k 5,parameters k 6]
    simp [f,parameters]
  rw [← act]
  exact (Koszul.isWeaklyRegular_ringEquiv e.toRingEquiv (l.take 7)).mp reg

theorem parameter_ideal :
    RingHom.ker (ternaryMap k).toRingHom = Ideal.ofList (parameterList k) := by
  rw [parameterList,Ideal.ofList_ofFn]
  let J := Ideal.span (Set.range (parameters k))
  have gen (i) : parameters k i ∈ J := Ideal.mem_span_range_self
  have diff (i : Fin 10) : X i - liftThree k (ternaryMap k (X i)) ∈ J := by
    fin_cases i <;> simp [ternaryMap,liftThree,ternaryEntries] <;>
      first | exact gen 0 | exact gen 1 | exact gen 2 | exact gen 3
            | exact gen 4 | exact gen 5 | exact gen 6
  let q := Ideal.Quotient.mk J
  have same : (q.comp (liftThree k).toRingHom).comp (ternaryMap k).toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ternaryMap,liftThree]
    · intro i
      change q (liftThree k (ternaryMap k (X i))) = q (X i)
      exact (sub_eq_zero.mp ((map_sub q _ _).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (diff i)))).symm
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro p hp
    have hz : ternaryMap k p = 0 := RingHom.mem_ker.mp hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    exact (RingHom.congr_fun same p).symm.trans
      (show q (liftThree k (ternaryMap k p)) = 0 by rw [hz,map_zero,map_zero])
  · rintro _ ⟨i,rfl⟩
    change ternaryMap k (parameters k i) = 0
    fin_cases i <;> simp [parameters,ternaryMap,ternaryEntries]

theorem parameter_intersection :
    pfIdeal k ⊓ Ideal.ofList (parameterList k) = Ideal.ofList (parameterList k) * pfIdeal k := by
  rw [← parameter_ideal,specialization_intersection]

private noncomputable def threeIdeal : Ideal T :=
  Ideal.span (Set.range (quadraticGenerators (X 0) (X 1) (X 2)))

private theorem reduce_ideal :
    pfIdeal k ⊔ Ideal.ofList (parameterList k) = (threeIdeal k).comap (ternaryMap k).toRingHom := by
  have im : (pfIdeal k).map (ternaryMap k).toRingHom = threeIdeal k := by
    rw [pfIdeal,Ideal.map_span,← Set.range_comp']
    have h : (fun i => (ternaryMap k).toRingHom (signedFive (X : Fin 10 → S) i)) =
        quadraticGenerators (X 0 : T) (X 1) (X 2) := funext (specialize_signed k)
    rw [h] <;> rfl
  rw [← parameter_ideal,← im,Ideal.comap_map_of_surjective (ternaryMap k).toRingHom (specialize_surjective k)] <;> rfl

private theorem specialized_variables (i : Fin 10) :
    ternaryMap k (X i) ∈ (threeIdeal k).radical := by
  let I := threeIdeal k
  let x : T := X 0
  let y : T := X 1
  let z : T := X 2
  have gen (j) : quadraticGenerators x y z j ∈ I := Ideal.mem_span_range_self
  have xy : x*y ∈ I := gen 0
  have xz : x*z ∈ I := gen 1
  have yy : x^2-y^2 ∈ I := gen 3
  have zz : x^2-z^2 ∈ I := gen 4
  have hx : x ∈ I.radical := by
    refine ⟨3,?_⟩
    rw [show x^3 = x*(x^2-y^2)+y*(x*y) by ring]
    exact I.add_mem (I.mul_mem_left _ yy) (I.mul_mem_left _ xy)
  have hy : y ∈ I.radical := by
    refine ⟨3,?_⟩
    rw [show y^3 = x*(x*y)-y*(x^2-y^2) by ring]
    exact I.sub_mem (I.mul_mem_left _ xy) (I.mul_mem_left _ yy)
  have hz : z ∈ I.radical := by
    refine ⟨3,?_⟩
    rw [show z^3 = x*(x*z)-z*(x^2-z^2) by ring]
    exact I.sub_mem (I.mul_mem_left _ xz) (I.mul_mem_left _ zz)
  change ternaryMap k (X i) ∈ I.radical
  rw [ternaryMap,aeval_X]
  change ternaryEntries x y z i ∈ I.radical
  fin_cases i <;> simp [ternaryEntries,hx,hy,hz,I.radical.neg_mem hx,I.radical.neg_mem hy,
    I.radical.neg_mem hz]

theorem parameter_radical :
    (pfIdeal k ⊔ Ideal.ofList (parameterList k)).radical =
      RingHom.ker (constantCoeff : S →+* k) := by
  have contained : pfIdeal k ⊔ Ideal.ofList (parameterList k) ≤
      RingHom.ker (constantCoeff : S →+* k) := by
    rw [pfIdeal,parameterList,Ideal.ofList_ofFn]
    refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      change (constantCoeff : S →+* k) (signedFive (X : Fin 10 → S) i) = 0
      fin_cases i <;> simp [signedFive,five]
    · rintro _ ⟨i,rfl⟩
      change (constantCoeff : S →+* k) (parameters k i) = 0
      fin_cases i <;> simp [parameters]
  refine le_antisymm ?_ ?_
  · rintro p ⟨n,hn⟩
    have h := RingHom.mem_ker.mp (contained hn)
    rw [map_pow] at h
    exact RingHom.mem_ker.mpr (eq_zero_of_pow_eq_zero h)
  · have le : RingHom.ker (constantCoeff : S →+* k) ≤ idealOfVars (Fin 10) k := by
      intro p hp
      rw [← pow_one (idealOfVars (Fin 10) k),mem_pow_idealOfVars_iff']
      intro d hd
      rw [(Finsupp.degree_eq_zero_iff d).mp (by omega),← constantCoeff_eq]
      exact RingHom.mem_ker.mp hp
    rw [reduce_ideal,← Ideal.comap_radical]
    refine le.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact specialized_variables k i

end FanoThreefolds.PanelE.GenusSixRecognition.ConeVertex
