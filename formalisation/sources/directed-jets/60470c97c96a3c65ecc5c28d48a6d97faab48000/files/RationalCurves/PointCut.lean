import RationalCurves.PointTwist
import MiyaokaMori.AlgebraicGeometry.Divisors.Effective.PushforwardTautologicalPowerPointDivisor

/-! The other role of the closed point in version 13. Its ideal is
invertible, with a unit section off the point and vanishing value there. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Point
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

variable {C : Scheme.{u}} (c : C)

abbrev I : C.Modules := (C.fromSpecResidueField c).ker.toModules

abbrev incl : I c ⟶ SheafOfModules.unit C.ringCatSheaf :=
  kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (C.fromSpecResidueField c).ker.subschemeι.toRingCatSheafHom)

variable (hc : IsClosed ({c} : Set C))

include hc in
theorem vanishes {U : C.Opens} (ha : IsAffineOpen U) (hx : c ∈ U) (s : Γ(I c,U)) :
    C.presheaf.germ U c hx ((incl c).app U s) ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk c) := by
  apply (Scheme.mem_ker_fromSpecResidueField_ideal_iff c hc ⟨U,ha⟩ hx _).mp
  exact Set.mem_of_mem_of_subset (Set.mem_range_self (f :=
    (incl c).val.app (Opposite.op U)) s) ((C.fromSpecResidueField c).ker.range_toModules_ι_app
      ⟨U,ha⟩).le

include hc in
theorem off {x : C} (hx : x ≠ c) :
    ∃ U : C.Opens, x ∈ U ∧ ∃ s : Γ(I c,U), (incl c).app U s = (1 : Γ(C,U)) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hxU,hUc⟩ :=
    C.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ({c}ᶜ : Set C) from hx) hc.isOpen_compl
  have h := (C.fromSpecResidueField c).ker.range_toModules_ι_app ⟨U,hU⟩
  rw [Scheme.ker_fromSpecResidueField_ideal_eq_top_of_notMem c hc ⟨U,hU⟩
    (fun e => hUc e rfl)] at h
  exact ⟨U,hxU,h.ge (show (1 : Γ(C,U)) ∈ (⊤ : Ideal Γ(C,U)) from Submodule.mem_top)⟩

section
variable {K : Type u} [Field K] (B : SmoothProjectiveCurve K) (y : B.carrier)
  (hy : IsClosed ({y} : Set B.carrier))

include hy in
theorem invertible : (I y).IsLineBundle := by
  obtain ⟨D,hD⟩ := B.exists_effectiveCartierDivisor_point y hy
  unfold I
  rw [← hD]
  exact D.isLineBundle

include hy in
theorem proper_point : ∃ z : B.carrier, z ≠ y := by
  by_contra! h
  have hm : IsMax y := fun z _ => (h z).le
  have e := Order.coheight_eq_zero.mpr hm
  rw [B.coheight_eq_one_of_isClosed y hy] at e
  exact one_ne_zero e

end
end
end RationalCurves.Point
