import RationalCurves.ClassifyingHom
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The ideal of the two congruences is the full kernel. The argument
uses the quotient itself as a test algebra, without a radical step. -/

open MvPolynomial
universe u
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 700000

variable {K D : Type u} {I U : Type} {A J : Type*} [Field K] [CommRing D] [Fintype I]
  {k e : ℕ} {F : Family K D I A J e}

variable {Q : I → Trunc (Parameters k U D) (k+1)}

def tupleMap (Q : I → Trunc (Parameters k U D) (k+1)) :
    Parameters k I D →ₐ[D] Parameters k U D :=
  { record C Q with commutes' := record_C _ _ }

theorem tupleMap_X (a : Fin k × I) : tupleMap Q (X a) = block Q a := record_X _ _ _

namespace Family.IsChart
variable (h : F.IsChart Q)

def descend (h : F.IsChart Q) : Parameters k I D ⧸ F.ideal k →ₐ[D] Parameters k U D :=
  Ideal.Quotient.liftₐ _ (tupleMap Q) fun _ hx => F.vanishing_record h.1 hx

include h in
theorem bijective : Function.Bijective h.descend := by
  let π := Ideal.Quotient.mk (F.ideal k)
  obtain ⟨g,hg,_⟩ := h.classifies π (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have l : Function.LeftInverse g h.descend := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hg a
  have z : h.descend.toRingHom.comp g = RingHom.id _ := by
    refine (h.classifies (record C Q) (F.vanishing_record h.1)).unique ?_ rfl
    rw [RingHom.comp_assoc,hg]
    rfl
  exact ⟨l.injective, fun x => ⟨g x, DFunLike.congr_fun z x⟩⟩

def equivalence (h : F.IsChart Q) :
    (Parameters k I D ⧸ F.ideal k) ≃ₐ[D] Parameters k U D :=
  AlgEquiv.ofBijective h.descend h.bijective

theorem on_mk (h : F.IsChart Q) (a : Parameters k I D) :
    h.equivalence (Ideal.Quotient.mk _ a) = tupleMap Q a := rfl

include h in
theorem surjective : Function.Surjective (tupleMap Q) := by
  intro y
  obtain ⟨x,rfl⟩ := h.equivalence.surjective y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨a,rfl⟩

include h in
theorem kernel : RingHom.ker (tupleMap Q).toRingHom = F.ideal k := by
  ext a
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, ← h.equivalence.injective.eq_iff,
    map_zero, on_mk]
  rfl

end Family.IsChart
end
end RationalCurves.Jets
