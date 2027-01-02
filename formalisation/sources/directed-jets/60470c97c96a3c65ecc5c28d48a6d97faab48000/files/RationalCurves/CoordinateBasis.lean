import RationalCurves.AdaptedCoordinates
import RationalCurves.RelativeEtaleCoordinates

/-! Centring by the given section leaves the relative differentials
unchanged. The resulting variables define an étale algebra over the base
polynomial ring, not just a nonsingular matrix at one point. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module MvPolynomial KaehlerDifferential
open scoped KaehlerDifferential
universe u
namespace RationalCurves.EtaleChart.Coordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {X S : Scheme.{u}} {p : X ⟶ S} {s : S ⟶ X} {V : X.Modules}
  {n r : ℕ} {i : V ⟶ dualSheaf (Omega p)} (c : Coordinates p s i n r)

def φ : Γ(S,c.base) →+* Γ(X,c.domain) := (p.appLE _ _ c.overBase).hom
def σ : Γ(X,c.domain) →+* Γ(S,c.base) := (s.appLE _ _ c.section_mem).hom

theorem retract (e : s ≫ p = 𝟙 S) (x : Γ(S,c.base)) : c.σ (c.φ x) = x := by
  have h : p.appLE _ _ c.overBase ≫ s.appLE _ _ c.section_mem = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE]
    have hel (f : S ⟶ S) (hf : f = 𝟙 S) (a : c.base ≤ f ⁻¹ᵁ c.base) :
        f.appLE _ _ a = 𝟙 _ := by
      subst f
      simp [Scheme.Hom.appLE]
      exact S.presheaf.map_id _
    exact hel _ e _
  exact ConcreteCategory.congr_hom h x

def center (j : Fin n) := c.functions j - c.φ (c.σ (c.functions j))

theorem at_section (e : s ≫ p = 𝟙 S) (j : Fin n) : c.σ (c.center j) = 0 := by
  rw [center,map_sub,c.retract e,sub_self]

abbrev formsIso :
    letI := c.φ.toAlgebra
    Γ(Omega p,c.domain) ≃ₗ[Γ(X,c.domain)] Ω[Γ(X,c.domain)⁄Γ(S,c.base)] :=
  Omega_appIso p c.baseAffine c.affine c.overBase

def basis : Basis (Fin n) Γ(X,c.domain) Γ(Omega p,c.domain) :=
  let h := ((c.forms.basis _ le_rfl).is_basis_iff_det).mpr c.basis_unit
  Basis.mk h.1 h.2.ge

theorem basis_apply (j : Fin n) : c.basis j = Tangent.d p (c.functions j) :=
  by simp [basis]

theorem center_d (j : Fin n) : Tangent.d p (c.center j) = c.basis j := by
  letI := c.φ.toAlgebra
  apply c.formsIso.injective
  rw [basis_apply]
  change Omega_appIso p c.baseAffine c.affine c.overBase (Tangent.d p (c.center j)) =
    Omega_appIso p c.baseAffine c.affine c.overBase (Tangent.d p (c.functions j))
  rw [Omega_appIso_d,Omega_appIso_d]
  change D Γ(S,c.base) Γ(X,c.domain) (c.functions j - algebraMap Γ(S,c.base)
    Γ(X,c.domain) (c.σ (c.functions j))) = _
  rw [map_sub, Derivation.map_algebraMap,sub_zero]

def coordinateMap {I : Type} (a : I ≃ Fin n) :
    MvPolynomial I Γ(S,c.base) →+* Γ(X,c.domain) :=
  MvPolynomial.eval₂Hom c.φ (c.center ∘ a)

theorem origin {I : Type} (a : I ≃ Fin n) (e : s ≫ p = 𝟙 S) :
    c.σ.comp (c.coordinateMap a) = MvPolynomial.eval (0 : I → Γ(S,c.base)) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    simp [coordinateMap, c.retract e]
  · intro b
    simp [coordinateMap, c.at_section e]

theorem etale [Smooth p] {I : Type} [Finite I] (a : I ≃ Fin n) :
    letI := (c.coordinateMap a).toAlgebra
    Algebra.Etale (MvPolynomial I Γ(S,c.base)) Γ(X,c.domain) := by
  let R := Γ(S,c.base)
  let B := Γ(X,c.domain)
  let P := MvPolynomial I R
  letI := c.φ.toAlgebra
  letI := (c.coordinateMap a).toAlgebra
  haveI : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq fun x => by
    change c.φ x = c.coordinateMap a (C x)
    rw [coordinateMap,eval₂Hom_C]
  haveI : Algebra.Smooth R B :=
    (show c.φ.Smooth from p.smooth_appLE c.baseAffine c.affine c.overBase)
  refine ⟨formallyEtale (((c.basis.map c.formsIso).reindex a.symm)) ?_,
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R P B⟩
  intro j
  rw [Basis.reindex_apply,Basis.map_apply]
  change c.formsIso (c.basis (a j)) = D R B (c.coordinateMap a (MvPolynomial.X j))
  rw [← c.center_d,coordinateMap,eval₂Hom_X']
  exact Omega_appIso_d p c.baseAffine c.affine c.overBase _

end
end RationalCurves.EtaleChart.Coordinates
