import FanoThreefolds.PanelEPointMarkedChartBaseChange
import FanoThreefolds.PanelEPointProjAtlasGlobalAlgebra

noncomputable section

open TensorProduct
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v w z

section MarkedAlgebra

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {R : Type w} {S : Type z} [CommRing R] [CommRing S] [p : Algebra k R] [q : Algebra K S]
  (e : CoefficientChange.RingComparison p q)

private def reversedPresentation : R ⊗[k] K ≃+* S :=
  (Algebra.TensorProduct.comm k R K).toRingEquiv.trans e.toRingEquiv

private theorem map_reversed :
    CoefficientChange.ringMap e =
      (reversedPresentation e).toRingHom.comp (algebraMap R (R ⊗[k] K)) := by
  ext a
  change e (1 ⊗ₜ[k] a) = e ((Algebra.TensorProduct.comm k R K) (a ⊗ₜ[k] (1 : K)))
  rw [Algebra.TensorProduct.comm_tmul]

/-- The coefficient ring extension on the chart is faithfully flat even for
projective schemes in distinct universes. Here is ideal contraction in those rings. -/
theorem comap_map_chart (I : Ideal R) :
    (I.map (CoefficientChange.ringMap e)).comap (CoefficientChange.ringMap e) = I := by
  let φ : R ⊗[k] K →+* S := (reversedPresentation e).toRingHom
  have bij : Function.Bijective φ := (reversedPresentation e).bijective
  have factor : CoefficientChange.ringMap e = φ.comp (algebraMap R (R ⊗[k] K)) := map_reversed e
  rw [factor, ← Ideal.map_map, ← Ideal.comap_comap, Ideal.comap_map_of_bijective φ bij,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- The rational evaluation extends to the actual upper chart. Its kernel is
the extension of the whole original maximal ideal, including all its equations. -/
theorem exists_extended_mark (x : R →ₐ[k] k) :
    ∃ y : S →ₐ[K] K, (∀ a, y (CoefficientChange.ringMap e a) = algebraMap k K (x a)) ∧
      RingHom.ker y = (RingHom.ker x).map (CoefficientChange.ringMap e) := by
  let w := reversedPresentation e
  let φ : R ⊗[k] K →+* S := w.toRingHom
  have onto : Function.Surjective φ := w.surjective
  let y : S →ₐ[K] K := (Algebra.TensorProduct.rid k K K).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K K) x).comp e.symm.toAlgHom)
  have restrict (a : R) : y (CoefficientChange.ringMap e a) = algebraMap k K (x a) := by
    change (Algebra.TensorProduct.rid k K K)
      ((Algebra.TensorProduct.map (AlgHom.id K K) x) (e.symm (e (1 ⊗ₜ[k] a)))) = _
    rw [e.symm_apply_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
  refine ⟨y,restrict,?_⟩
  let r : R ⊗[k] K →+* K := y.toRingHom.comp φ
  let s : R ⊗[k] K →+* K := (pointBase_chartPoint K x).toRingHom
  have pure (a : R) (c : K) : r (a ⊗ₜ[k] c) = s (a ⊗ₜ[k] c) := by
    change y (e ((Algebra.TensorProduct.comm k R K) (a ⊗ₜ[k] c))) =
      pointBase_chartPoint K x (a ⊗ₜ[k] c)
    rw [Algebra.TensorProduct.comm_tmul, pointBase_chartPoint_tmul]
    calc
      y (e (c ⊗ₜ[k] a)) = y (e (c • (1 ⊗ₜ[k] a))) :=
        congrArg (fun v : K ⊗[k] R => y (e v)) (tmul_eq_smul_one_tmul c a)
      _ = c • y (e (1 ⊗ₜ[k] a)) :=
        (y.toLinearMap.comp e.toLinearEquiv.toLinearMap).map_smul c (1 ⊗ₜ[k] a)
      _ = c * y (CoefficientChange.ringMap e a) := rfl
      _ = algebraMap k K (x a) * c :=
        (congrArg (fun b : K => c * b) (restrict a)).trans (mul_comm _ _)
      _ = x a • c := (Algebra.smul_def (x a) c).symm
  have comp : r = s := by
    apply RingHom.ext
    intro v
    induction v using TensorProduct.induction_on with
    | zero => exact r.map_zero.trans s.map_zero.symm
    | add a b ha hb =>
      exact (r.map_add a b).trans ((congrArg₂ (fun u v : K => u + v) ha hb).trans (s.map_add a b).symm)
    | tmul a c => exact pure a c
  have kerEq : (RingHom.ker y.toRingHom).comap φ = RingHom.ker (pointBase_chartPoint K x) :=
    congrArg (fun f : R ⊗[k] K →+* K => RingHom.ker f) comp
  have factor : CoefficientChange.ringMap e = φ.comp (algebraMap R (R ⊗[k] K)) := map_reversed e
  calc
    RingHom.ker y = ((RingHom.ker y.toRingHom).comap φ).map φ :=
      (Ideal.map_comap_of_surjective φ onto (RingHom.ker y.toRingHom)).symm
    _ = (RingHom.ker (pointBase_chartPoint K x)).map φ := congrArg (fun J => Ideal.map φ J) kerEq
    _ = ((RingHom.ker x).map (algebraMap R (R ⊗[k] K))).map φ :=
      congrArg (fun J => Ideal.map φ J) (pointBase_chartPoint_ker K x)
    _ = (RingHom.ker x).map (φ.comp (algebraMap R (R ⊗[k] K))) := Ideal.map_map _ _
    _ = (RingHom.ker x).map (CoefficientChange.ringMap e) :=
      congrArg (fun f : R →+* S => (RingHom.ker x).map f) factor.symm

/-- Test containment in all powers after extending both ideals through the marked chart map. -/
theorem marked_chart_power_iff (I P : Ideal R) (J Q : Ideal S)
    (hI : I.map (CoefficientChange.ringMap e) = J) (hP : P.map (CoefficientChange.ringMap e) = Q)
    (n : ℕ) : J ≤ Q ^ n ↔ I ≤ P ^ n := by
  rw [← hI, ← hP, ← Ideal.map_pow, Ideal.map_le_iff_le_comap, comap_map_chart]

end MarkedAlgebra
end FanoThreefolds.PanelE.PointProjAtlas
