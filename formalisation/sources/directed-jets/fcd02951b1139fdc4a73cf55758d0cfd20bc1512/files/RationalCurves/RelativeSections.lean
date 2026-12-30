import RationalCurves.RegularJetSheaf
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.QcSectionsBasicOpenLocalization

/-! Lifts on a finite affine cover give an epimorphism. The
quasi-coherence needed to pass to smaller opens is only that
of the target. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.RelativeSerre
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

variable {X Y C : Scheme.{u}}

variable {A B : C.Modules} [B.IsQuasicoherent] (q : A ⟶ B)

theorem basic_onto (U : C.affineOpens) (hq : Function.Surjective (q.app U.1))
    (f : Γ(C,U.1)) : Function.Surjective (q.app (C.basicOpen f)) := by
  intro s
  obtain ⟨n,t,h⟩ := exists_pow_smul_eq_map_basicOpen B U.2 f s
  obtain ⟨x,rfl⟩ := hq t
  let a := restriction (C.basicOpen_le f) f
  have ha : IsUnit a := C.toRingedSpace.isUnit_res_basicOpen f
  obtain ⟨b,hb⟩ := (ha.pow n).exists_left_inv
  change B.res (C.basicOpen_le f) (q.app U.1 x) = a^n • s at h
  refine ⟨b • A.res (C.basicOpen_le f) x,?_⟩
  rw [Hom.app_smul,Pfaffian.res_apply,h,smul_smul,hb,one_smul]

theorem covered
    (h : ∀ x : C, ∃ U : C.affineOpens, x ∈ U.1 ∧ Function.Surjective (q.app U.1)) :
    Epi q := by
  apply QuotientBasis.epi (G := fun W => Function.Surjective (q.app W)) _ q (fun _ hs => hs)
  intro W x hx
  obtain ⟨U,hxU,hu⟩ := h x
  obtain ⟨f,hf,hx'⟩ := U.2.exists_basicOpen_le ⟨x,hx⟩ hxU
  exact ⟨C.basicOpen f,hx',hf,basic_onto q U hu f⟩

theorem finite_cover [CompactSpace C] (P : C.affineOpens → ℕ → Prop)
    (h : ∀ U : C.affineOpens, ∃ N : ℕ, ∀ m ≥ N, P U m) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x : C, ∃ U : C.affineOpens, x ∈ U.1 ∧ P U m := by
  classical
  obtain ⟨s,hs,cover⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact (Set.univ : Set C) ∧ IsOpen Set.univ from ⟨isCompact_univ,isOpen_univ⟩)
  choose a ha using h
  refine ⟨hs.toFinset.sup a,fun m hm x => ?_⟩
  have hx : x ∈ ⋃ U ∈ s, (U : C.Opens) := cover ▸ Set.mem_univ x
  obtain ⟨U,hU,hxU⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨U,hxU,ha U m ((Finset.le_sup (f := a) (hs.mem_toFinset.mpr hU)).trans hm)⟩

end
end RationalCurves.RelativeSerre
