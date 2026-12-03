import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import StacksFrontier.RingTheory.Koszul.FlatBaseChange
import StacksFrontier.RingTheory.MvPolynomial.VariablesRegular

open Module MvPolynomial RingTheory.Sequence

namespace FanoThreefolds.PanelB

universe u
variable {k : Type u} [Field k]
local notation "S" => MvPolynomial (Fin 7) k
local notation "V" => homogeneousSubmodule (Fin 7) k 1

/-- The four independent hyperplanes defining the Artinian reduction are a
regular sequence on the ambient homogeneous coordinate ring itself. -/
theorem degreeFive_ambient_parameters_regular (x : Fin 4 → V) (ind : LinearIndependent k x) :
    IsWeaklyRegular S [(x 0).val, (x 1).val, (x 2).val, (x 3).val] := by
  classical
  let T : Basis (Fin 7) k V := (Basis.span (MvPolynomial.linearIndependent_X (Fin 7) k)).map
    (LinearEquiv.ofEq _ _ MvPolynomial.homogeneousSubmodule_one_eq_span_X.symm)
  have TX (i : Fin 7) : (T i).val = X i := by
    simp only [T, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  letI : Module.Finite k V := Module.Finite.of_basis T
  have dimV : Module.finrank k V = 7 := by simpa using Module.finrank_eq_card_basis T
  have extend {n : ℕ} (v : Fin n → V) (hv : LinearIndependent k v) (hn : n < 7) :
      ∃ a : V, LinearIndependent k (Fin.snoc v a : Fin (n+1) → V) := by
    have proper : Submodule.span k (Set.range v) ≠ ⊤ := by
      intro eq
      have d := finrank_span_eq_card hv
      rw [eq, finrank_top, dimV, Fintype.card_fin] at d
      omega
    have outside : ∃ a : V, a ∉ Submodule.span k (Set.range v) := by
      by_contra! hall
      exact proper (top_unique fun a _ => hall a)
    obtain ⟨a,ha⟩ := outside
    exact ⟨a,hv.finSnoc ha⟩
  obtain ⟨a,ha⟩ := extend x ind (by decide)
  obtain ⟨b,hb⟩ := extend (Fin.snoc x a) ha (by decide)
  obtain ⟨c,hc⟩ := extend (Fin.snoc (Fin.snoc x a) b) hb (by decide)
  let v : Fin 7 → V := Fin.snoc (Fin.snoc (Fin.snoc x a) b) c
  let B := basisOfLinearIndependentOfCardEqFinrank' v hc (by simpa using dimV.symm)
  let L := T.equiv B (Equiv.refl (Fin 7))
  let subst (U : V →ₗ[k] V) : S →ₐ[k] S := MvPolynomial.aeval fun i => (U (T i)).val
  have on (U : V →ₗ[k] V) (w : V) : subst U w.val = (U w).val := by
    have eq : (subst U).toLinearMap.comp (homogeneousSubmodule (Fin 7) k 1).subtype = (homogeneousSubmodule (Fin 7) k 1).subtype.comp U := by
      apply T.ext
      intro i
      change subst U (T i).val = (U (T i)).val
      rw [TX]
      exact MvPolynomial.aeval_X _ _
    exact LinearMap.congr_fun eq w
  have inverse (U : V ≃ₗ[k] V) :
      (subst U.toLinearMap).comp (subst U.symm.toLinearMap) = AlgHom.id k S := by
    apply MvPolynomial.algHom_ext
    intro i
    change subst U.toLinearMap (subst U.symm.toLinearMap (X i)) = X i
    rw [←TX i,on,on]
    exact congrArg Subtype.val (U.apply_symm_apply (T i))
  let e := AlgEquiv.ofAlgHom (subst L.toLinearMap) (subst L.symm.toLinearMap) (inverse L) (inverse L.symm)
  have acts (i : Fin 7) : e (X i) = (v i).val := by
    change subst L.toLinearMap (X i) = (v i).val
    rw [←TX i,on]
    have eq : L (T i)=B i := by simp [L]
    exact congrArg Subtype.val (eq.trans (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hc _) i))
  let l := List.ofFn (X : Fin 7 → S)
  have regular : IsWeaklyRegular S (l.take 4) :=
    ((isWeaklyRegular_append_iff S (l.take 4) (l.drop 4)).mp
      (by simpa only [List.take_append_drop] using MvPolynomial.isWeaklyRegular_ofFn_X (R:=k) 6)).1
  have t := (Koszul.isWeaklyRegular_ringEquiv e.toRingEquiv (l.take 4)).mp regular
  have first : l.take 4 = [X 0, X 1, X 2, X 3] := by rfl
  rw [first] at t
  have coord (i : Fin 4) : v (i.castSucc.castSucc.castSucc) = x i := by
    simp only [v,Fin.snoc_castSucc]
  simpa only [List.map_cons,List.map_nil,AlgEquiv.coe_toRingEquiv,acts,
    show v 0 = x 0 from coord 0, show v 1 = x 1 from coord 1,
    show v 2 = x 2 from coord 2, show v 3 = x 3 from coord 3] using t

/-- The same sequence is regular on both polynomial free modules in the
minimal resolution. -/
theorem degreeFive_free_parameters_regular (x : Fin 4 → V) (ind : LinearIndependent k x) (m : ℕ) :
    IsWeaklyRegular (Fin m → S) [(x 0).val, (x 1).val, (x 2).val, (x 3).val] :=
  ((TensorProduct.lid S (Fin m → S)).isWeaklyRegular_congr _).mp
    (degreeFive_ambient_parameters_regular x ind).isWeaklyRegular_rTensor

end FanoThreefolds.PanelB
