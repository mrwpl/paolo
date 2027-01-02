import RationalCurves.SeedCollinearity
import RationalCurves.PrimitiveColumn
import RationalCurves.RadialRanks

/-! On any open admitting a frame adapted to the radial sequence,
the multiplier cannot be in a proper ideal. Use the universal 1-jet
and the linear part of polynomial generation, over the section ring. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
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

namespace Data.Chart
variable {d} (P : d.Chart n r)


open EtaleChart.Coordinates
variable {U : X.Opens} {A : U.toScheme.Opens}
  (a : A ≤ U.ι ⁻¹ᵁ P.c.base) [Smooth (π₁ d.equations)]

open Jets

theorem multiplier_unit [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) {x : X} (hx : x ∈ P.c.base)
    (h : BundleRank ((Scheme.Modules.pullback U.ι).obj V) r)
    (D : (sequenceOver d.equations i h).Chart A r) :
    IsUnit (P.multiplier a) := by
  obtain ⟨f,hf⟩ := P.universal_exists hc hx 1
  let B := (P.c.seedFrame U.ι).basis A a
  let z := sectionAxis d.equations i U A
  let α := (U.ι.appLE _ A a).hom
  let L := Ideal.span ({P.multiplier a} : Set Γ(U.toScheme,A))
  apply primitive_column B (D.total.basis A le_rfl)
  rw [D.total_first]
  apply separate α (0 : Fin 1) (fun t => B.repr z t) (P.is_chart hf).surjective L
  rintro ⟨q,j⟩
  have hq : q = 0 := Subsingleton.elim _ _
  subst q
  have e : dotFirst α (0 : Fin 1) (fun t => B.repr z t) (block (f ∘ P.w) (0,j)) =
      P.component a j z := by
    unfold dotFirst
    simp_rw [P.taylor_linear hc hx hf]
    exact P.component_sum a j z
  rw [e]
  exact Ideal.mem_span_singleton.mpr ⟨P.seedComponent a j,P.axis_formula a j⟩

end Data.Chart
end Cone
end
end RationalCurves
