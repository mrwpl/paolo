import RationalCurves.EveryPoint.BaseCharacter
import RationalCurves.EveryPoint.FiniteCharacter
import RationalCurves.EveryPoint.FieldSolution

/-! A representative of the geometric generic point, over a *finite*
extension of the horizontal curve's own function field. -/

open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint

noncomputable def atGeneric {B X : Scheme.{u}} [IsIntegral B] (g : B ⟶ X) (A : X.Opens)
    (ha : g (genericPoint B) ∈ A) : Γ(X,A) →+* B.functionField :=
  (B.presheaf.germ (g ⁻¹ᵁ A) _ ha).hom.comp (g.app A).hom

end RationalCurves.EveryPoint

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4200
open Jets Ambient
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] {d : Data i} {n r k : ℕ}
variable {f : C ⟶ X}

namespace Plot.Extension
open EveryPoint
variable (P : d.Plot f n r k) [IsIntegral C] [NeZero k]


variable {Z : Scheme.{u}} [IsIntegral Z] (j : Z ⟶ P.total) [IsClosedImmersion j]
    (hz : (j ≫ P.π) (genericPoint Z) ∈ P.site.toOpens)

theorem finite_lift (w : P.chartRing)
    (hw : w ∉ (P.atPoint j (genericPoint Z) hz).asHomogeneousIdeal) :
    ∃ (L : Type u) (_ : Field L) (ι : Z.functionField →+* L) (β : P.coordinates →+* L),
      ι.Finite ∧ coefficientMap P β = ι.comp (atGeneric (j ≫ P.π) _ hz) ∧
      (∀ a ∈ (P.atPoint j (genericPoint Z) hz).asHomogeneousIdeal, β (P.ambient a) = 0) ∧
      β (P.ambient w) ≠ 0 := by
  let S := algebra (d.curveLine f) k (d.N+1)
  let A : C.affineOpens := ⟨P.site.toOpens,P.site.2⟩
  let l := j ≫ P.ι
  haveI : IsClosedImmersion l := by unfold l; infer_instance
  have hz' : (l ≫ (Scheme.relativeProj S).hom) (genericPoint Z) ∈ A.1 := hz
  obtain ⟨E,hE,ρ,χ,hχ,ha⟩ := lift_relative S A l hz'
  let φ := χ.comp P.ambient.symm.toRingHom
  have e (a : P.chartRing) : φ (P.ambient a) = χ a := by
    change χ (P.ambient.symm (P.ambient a)) = _
    rw [RingEquiv.symm_apply_apply]
  have h₀ (r : Γ(C,P.site.toOpens)) :
      φ (MvPolynomial.C r) = ρ (atGeneric (j ≫ P.π) _ hz r) := by
    have er := e (S.sectionsUnitHom A.1 r)
    unfold ambient at er
    rw [local_scalar] at er
    exact er.trans (ha r)
  have hw' : φ (P.ambient w) ≠ 0 := by rw [e]; exact (hχ _).not.mpr hw
  obtain ⟨L,hL,ι,β,hι,hβ,hv,hw''⟩ := finite_character ρ _ φ h₀ _ hw'
  refine ⟨L,hL,ι,β,hι,hβ,fun a ham => hv ?_,hw''⟩
  exact RingHom.mem_ker.mpr ((e a).trans ((hχ a).mpr ham))

end Plot.Extension
end
end RationalCurves.Cone.Data
