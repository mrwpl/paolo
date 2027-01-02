import RationalCurves.ConeBlockChanges
import RationalCurves.ParameterTransport
import RationalCurves.GradedDescent

/-! The universal chart data over the regular locus. A base morphism
is retained throughout, so the same proof applies along the test curve. -/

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

open Jets

structure Data.Param (n r k : ℕ) where
  patch : d.Chart n r
  inhabited : ∃ x, x ∈ patch.c.base
  arc : Γ(punctured d.equations,patch.c.domain) →+*
    Trunc (Parameters k (Fin (r+1)) Γ(X,patch.c.base)) (k+1)
  universal : patch.c.Universal arc

namespace Data.Param
variable {d} {k : ℕ} (P Q : d.Param n r k) {Y : Scheme.{u}} (l : Y ⟶ X)
    {A : Y.Opens} (a : A ≤ l ⁻¹ᵁ P.patch.c.base) (b : A ≤ l ⁻¹ᵁ Q.patch.c.base)

def tuple := P.arc ∘ P.patch.w

theorem generates : Generates P.tuple := (P.patch.is_chart P.universal).surjective

theorem graded : Graded wt wt (tupleMap P.tuple).toRingHom := P.patch.graded P.universal

def coeffs := (l.appLE P.patch.c.base A a).hom

def scale := P.patch.factor Q.patch l a b

theorem seed_transport (j : Fin (d.N+1)) :
    Q.coeffs l b (Q.patch.family.s j) = P.scale Q l a b * P.coeffs l a (P.patch.family.s j) := by
  have h : A ≤ l ⁻¹ᵁ (P.patch.c.base ⊓ Q.patch.c.base) := le_inf a b
  have e := congrArg (l.appLE _ A h).hom
    (P.patch.seed_change Q.patch inf_le_left inf_le_right j)
  rw [map_mul,Chart.toSmaller,Chart.toSmaller] at e
  exact e

theorem base_transport :
    (P.coeffs l a).comp P.patch.family.κ = (Q.coeffs l b).comp Q.patch.family.κ := by
  have e : (overField K X).appLE ⊤ _ le_top ≫ l.appLE _ A a =
      (overField K X).appLE ⊤ _ le_top ≫ l.appLE _ A b := by
    rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
  exact RingHom.ext fun t =>
    ConcreteCategory.congr_hom e ((Scheme.ΓSpecIso (CommRingCat.of K)).inv t)

theorem defined : ∃! φ, Transports (P.coeffs l a) (Q.coeffs l b) (P.scale Q l a b)
    P.tuple Q.tuple φ :=
  transport_exists P.patch.family Q.patch.family _ _ _ (P.base_transport Q l a b)
    (P.seed_transport Q l a b) rfl (fun i =>
      ⟨d.equations.deg i,d.equations.homogeneous i⟩)
    rfl (P.patch.is_chart P.universal) (Q.patch.is_chart Q.universal)

def change := (P.defined Q l a b).exists.choose

theorem change_spec : Transports (P.coeffs l a) (Q.coeffs l b) (P.scale Q l a b)
    P.tuple Q.tuple (P.change Q l a b) := (P.defined Q l a b).exists.choose_spec

theorem change_graded : Graded wt wt (P.change Q l a b).toRingHom :=
  (P.change_spec Q l a b).graded Q.generates P.graded Q.graded

end Data.Param
end Cone
end
end RationalCurves
