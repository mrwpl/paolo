import RationalCurves.ChartRestriction

/-! Change of all ambient blocks by a single unit of the base. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {K D E R S : Type u} {I U : Type} {A J : Type*} [Fintype I] [Field K] [CommRing D] [CommRing E] [CommRing R] [CommRing S]
  {k e : ℕ} {F : Family K D I A J e} {x : I → Trunc (Parameters k U D) (k+1)}

theorem rescale_comp (a b : R) (p : Parameters k I R) :
    rescale a (rescale b p) = rescale (a*b) p := by
  have e : (rescale (k := k) (I := I) a).comp (rescale b) = rescale (a*b) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,rescale_X,map_mul,rescale_C,rescale_X,rescale_X,
      map_mul,mul_assoc,mul_left_comm]
  exact DFunLike.congr_fun e p

theorem rescale_one (p : Parameters k I R) : rescale 1 p = p := by
  have e : rescale (I := I) (k := k) (1 : R) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [rescale_X,map_one,one_mul]
    rfl
  exact DFunLike.congr_fun e p

theorem rescale_map (f : R →+* S) (a : R) (p : Parameters k I R) :
    map f (rescale a p) = rescale (f a) (map f p) := by
  have e : (map f).comp (rescale (k := k) (I := I) a).toRingHom =
      (rescale (f a)).toRingHom.comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro d
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rescale_C,map_C]
    · intro i
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rescale_X,
        map_mul,map_C,map_X]
  exact DFunLike.congr_fun e p

theorem rescale_graded (a : R) : Graded wt wt (rescale (k := k) (I := I) a).toRingHom := by
  constructor
  · intro d
    change IsWeightedHomogeneous wt (rescale a (C d : Parameters k I R)) _
    rw [rescale_C]
    exact isWeightedHomogeneous_C _ _
  · intro b
    change IsWeightedHomogeneous wt (rescale a (X b)) _
    rw [rescale_X]
    exact (isWeightedHomogeneous_X _ _ _).C_mul _

def rescalePiece (a : R) (m : ℕ) :
    Module.End R (Piece k I R m) :=
  (rescale a).toLinearMap.restrict fun _ hp => (rescale_graded a).image hp

end
end RationalCurves.Jets
