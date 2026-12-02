import FanoThreefolds.PanelBRestartRecognitionMatrixNakayama
import FanoThreefolds.PanelBRecognitionSequenceReduction

open MvPolynomial Matrix RingTheory.Sequence
open scoped Pointwise
universe u v
namespace FanoThreefolds.PanelB

section Specialization
variable {S : Type u} {R : Type v} [CommRing S] [CommRing R]

/-- The kernel of a coordinatewise specialization of a free module is its
parameter ideal times the module, including free modules of rank one. -/
theorem vector_mem_parameter_smul_iff {m : ℕ} (f : S →+* R) (v : Fin m → S) :
    v ∈ RingHom.ker f • (⊤ : Submodule S (Fin m → S)) ↔ ∀ i, f (v i)=0 := by
  classical
  let P := RingHom.ker f
  constructor
  · intro mem i
    let ev : (Fin m → S) →ₗ[S] S := LinearMap.proj i
    have h : ev v ∈ P • (⊤ : Ideal S) := Submodule.smul_top_le_comap_smul_top P ev mem
    change v i ∈ P • (⊤ : Ideal S) at h
    have hp : v i ∈ P := by simpa only [Ideal.smul_eq_mul,Ideal.mul_top] using h
    exact RingHom.mem_ker.mp hp
  · intro h
    have components (i : Fin m) : Pi.single i (v i) ∈ P • (⊤ : Submodule S (Fin m → S)) := by
      have scalarMem := Submodule.smul_mem_smul (RingHom.mem_ker.mpr (h i))
        (show Pi.single i (1:S) ∈ (⊤ : Submodule S (Fin m → S)) from trivial)
      have eq : Pi.single i (v i) = v i • Pi.single i (1:S) := by
        simpa only [LinearMap.single_apply,smul_eq_mul,mul_one] using
          (LinearMap.single S (fun _ : Fin m => S) i).map_smul (v i) (1:S)
      exact eq.symm ▸ scalarMem
    have all := (P • (⊤ : Submodule S (Fin m → S))).sum_mem fun i (_ : i ∈ Finset.univ) => components i
    simpa only [Finset.univ_sum_single] using all

/-- A relation on the specialized matrix lifts to an exact relation. The
intersection needed is on the image submodule of the preceding differential. -/
theorem matrix_relation_lifts {m l : ℕ} (f : S →+* R) (onto : Function.Surjective f)
    (D : Matrix (Fin m) (Fin l) S)
    (meet : LinearMap.range D.mulVecLin ⊓ (RingHom.ker f • ⊤) =
      RingHom.ker f • LinearMap.range D.mulVecLin)
    (v : Fin l → R) (van : (D.map f).mulVec v=0) :
    ∃ w : Fin l → S, (∀ i, f (w i)=v i) ∧ D.mulVec w=0 := by
  classical
  let P := RingHom.ker f
  choose a ha using fun i => onto (v i)
  have ea : f ∘ a = v := funext ha
  have mem : D.mulVec a ∈ LinearMap.range D.mulVecLin ⊓ (P • ⊤) := by
    refine ⟨⟨a,rfl⟩,(vector_mem_parameter_smul_iff f _).2 fun i => ?_⟩
    exact (f.map_mulVec D a i).trans (by rw [ea]; exact congrFun van i)
  have mapEq : (P • (⊤ : Submodule S (Fin l → S))).map D.mulVecLin = P • LinearMap.range D.mulVecLin := by
    rw [Submodule.map_smul'',Submodule.map_top]
  have hit : D.mulVec a ∈ (P • (⊤ : Submodule S (Fin l → S))).map D.mulVecLin := by
    rw [mapEq,←meet]
    exact mem
  obtain ⟨b,pb,hb⟩ := hit
  refine ⟨a-b,fun i => ?_,?_⟩
  · change f (a i-b i)=v i
    rw [map_sub,ha,(vector_mem_parameter_smul_iff f b).1 pb i,sub_zero]
  · change D.mulVecLin (a-b)=0
    exact (D.mulVecLin.map_sub a b).trans (sub_eq_zero.mpr hb.symm)

/-- If the specialized columns generate the specialized kernel and the
intersection with the parameter ideal is exact, they generate modulo that
ideal times the genuine kernel. -/
theorem matrix_spans_mod_parameters {m l : ℕ} (f : S →+* R) (onto : Function.Surjective f)
    (D : Matrix (Fin m) (Fin l) S) (N : Submodule S (Fin m → S))
    (range_le : LinearMap.range D.mulVecLin ≤ N)
    (meet : N ⊓ (RingHom.ker f • ⊤) = RingHom.ker f • N)
    (spec : ∀ z ∈ N, f ∘ z ∈ LinearMap.range (D.map f).mulVecLin) :
    N ≤ LinearMap.range D.mulVecLin ⊔ RingHom.ker f • N := by
  classical
  intro z hz
  obtain ⟨c,hc⟩ := spec z hz
  choose a ha using fun i => onto (c i)
  have ea : f ∘ a=c := funext ha
  let w := D.mulVecLin a
  have hit : w ∈ LinearMap.range D.mulVecLin := ⟨a,rfl⟩
  have vanish : z-w ∈ RingHom.ker f • (⊤ : Submodule S (Fin m → S)) := by
    apply (vector_mem_parameter_smul_iff f _).2
    intro i
    change f (z i-D.mulVec a i)=0
    rw [map_sub,f.map_mulVec,ea,show (D.map f).mulVec c i = f (z i) from congrFun hc i,sub_self]
  have diff : z-w ∈ RingHom.ker f • N := by
    rw [←meet]
    exact ⟨N.sub_mem hz (range_le hit),vanish⟩
  exact Submodule.mem_sup.mpr ⟨w,hit,z-w,diff,by abel⟩

end Specialization
end FanoThreefolds.PanelB
