import RationalCurves.ChartScalarExtension

/-! The polynomial restriction onto the free chart commutes with
further restriction of scalars, and with the scalar change on the
ambient coefficient blocks. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {K D E R S : Type u} {I U : Type} {A J : Type*} [Fintype I] [Field K] [CommRing D] [CommRing E] [CommRing R] [CommRing S]
  {k e : ℕ} {F : Family K D I A J e} {x : I → Trunc (Parameters k U D) (k+1)}

theorem induced_X (α : D →+* R) (b : Fin k × I) :
    tupleMap (induced x α) (X b) = map α (block x b) := by
  rw [tupleMap_X,induced,block_push]

theorem induced_C (α : D →+* R) (s : R) :
    tupleMap (induced x α) (C s) = C s := (tupleMap _).commutes s

theorem induced_natural (α : D →+* R) (f : R →+* S) (p : Parameters k I R) :
    map f (tupleMap (induced x α) p) = tupleMap (induced x (f.comp α)) (map f p) := by
  have e : (map f).comp (tupleMap (induced x α)).toRingHom =
      (tupleMap (induced x (f.comp α))).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro d
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        induced_C,map_C]
    · intro i
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        induced_X,map_X,map_map]
  exact DFunLike.congr_fun e p

def rescale (c : R) : Parameters k I R →ₐ[R] Parameters k I R :=
  aeval (fun i => C c * X i)

theorem rescale_X (c : R) (j : Fin k × I) : rescale c (X j) = C c * X j := aeval_X _ _

theorem rescale_C (c d : R) : (rescale (k := k) (I := I) c) (C d) = C d :=
  (rescale _).commutes d

theorem Transports.compat {y : I → Trunc (Parameters k U E) (k+1)}
    {α : D →+* R} {β : E →+* R} {c : R}
    {φ : Parameters k U R →ₐ[R] Parameters k U R}
    (h : Transports α β c x y φ) (p : Parameters k I R) :
    φ (tupleMap (induced y β) p) = tupleMap (induced x α) (rescale c p) := by
  have e : φ.comp (tupleMap (induced y β)) = (tupleMap (induced x α)).comp (rescale c) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,AlgHom.comp_apply,rescale_X,map_mul,induced_C,induced_X,induced_X,h j]
  exact DFunLike.congr_fun e p

end
end RationalCurves.Jets
