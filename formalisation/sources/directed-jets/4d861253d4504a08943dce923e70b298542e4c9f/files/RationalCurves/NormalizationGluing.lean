import RationalCurves.NormalizeAxis

/-! In the normalized exact sequence 1 maps to the actual seed
tuple, in the line frame of every adapted chart. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open EtaleChart
open MiyaokaMori.DualPullback
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) {r n : ℕ}


namespace Data
variable {U : X.Opens} {A B : U.toScheme.Opens} (h : U ≤ Pfaffian.splitOpen i r)

variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
  [Smooth (π₁ d.equations)] (hc : CharZero K ∨ IsIso i)

def radial : Radial.Sequence (extension d.equations i U)
    ((Scheme.Modules.pullback U.ι).obj V) :=
  let S := d.adapted h
  let β := (d.normalize h n hc).iso
  have hz : (β.inv ≫ S.i) ≫ S.p = 0 := by rw [Category.assoc,S.zero,comp_zero]
  have e : CategoryTheory.ShortComplex.mk S.i S.p S.zero ≅
      CategoryTheory.ShortComplex.mk _ _ hz :=
    CategoryTheory.ShortComplex.isoMk β (Iso.refl _) (Iso.refl _)
      (by simp) (by simp)
  ⟨_,S.p,hz,CategoryTheory.ShortComplex.shortExact_of_iso e S.exact⟩

theorem radial_projection : (d.radial h n hc).p = restrictedProjection d.equations i U := rfl

theorem normalized_local (Z : d.AxisOpen h n A) :
    Z.P.multiplier Z.inside • (d.radial h n hc).inc A 1 =
      sectionAxis d.equations i U A := by
  let S := d.adapted h
  let e := d.normalize h n hc
  let y : Γ(U.toScheme,A) := Scheme.Modules.Hom.app e.iso.inv A (1 : Γ(U.toScheme,A))
  have he : Scheme.Modules.Hom.app e.iso.hom A y = (1 : Γ(U.toScheme,A)) := by
    unfold y
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,Iso.inv_hom_id]
    rfl
  let z : Nonempty (d.AxisOpen h n A) := ⟨Z⟩
  have h₁ : d.axisTriv h n hc z y = (1 : Γ(U.toScheme,A)) :=
    (e.iso_on z y).symm.trans he
  rw [axisTriv_apply,Chart.multiplier_eq z.some.P z.some.inside Z.P Z.inside] at h₁
  change Z.P.multiplier Z.inside • S.inc A y = S.inc A 1
  rw [← _root_.map_smul,smul_eq_mul,h₁]

theorem radial_seed (Z : d.AxisOpen h n A) (j : Fin (d.N+1)) :
    Z.P.component Z.inside j ((d.radial h n hc).inc A 1) = Z.P.seedComponent Z.inside j := by
  apply (Z.P.multiplier_unit Z.inside hc Z.nonempty.choose_spec
    (Pfaffian.pulledRank (i := i) (r := r) U.ι (fun y => h y.property)) Z.D).mul_left_cancel
  rw [← smul_eq_mul,← _root_.map_smul, d.normalized_local h n hc Z, Z.P.axis_formula]

end Data
end Cone
end
end RationalCurves
