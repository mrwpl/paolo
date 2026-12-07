import FanoThreefolds.PanelEPointCompleteAffineRestriction
import FanoThreefolds.PanelEPointCompleteValuesExtension

noncomputable section

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelE.PointCover
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
  {X : Scheme.{u}} {Y : Scheme.{v}} (s : X ⟶ Spec (.of k)) (t : Y ⟶ Spec (.of K))

/-- Extend the actual complete anticanonical base ideal on an affine open if the
complete spaces of sections extend compatibly with the chart. The section ring map
is given explicitly, including its comparison with the scalar-extension presentation. -/
theorem completeAffineIdeal_map_of_restriction
    [Stacks.Ample.IsInvertibleModule X (canonicalBundle s)]
    [Stacks.Ample.IsInvertibleModule X (sheafDual (canonicalBundle s))]
    [Stacks.Ample.IsInvertibleModule Y (canonicalBundle t)]
    [Stacks.Ample.IsInvertibleModule Y (sheafDual (canonicalBundle t))]
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V)
    (ft : (openCoeffHom s U).hom.FiniteType) (e : openRingChange s t U V)
    (φ : Γ(X,U) →+* Γ(Y,V)) (coeff : CoefficientChange.ringMap e = φ)
    (E : K ⊗[k] ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s))) ≃ₗ[K]
      ↑(globalSectionsOverField K t (sheafDual (canonicalBundle t))))
    (p : K ⊗[k] Sec s (sheafDual (canonicalBundle s)) U ≃ₗ[K] Sec t (sheafDual (canonicalBundle t)) V)
    (chartEq : p = localChange s t hU hV ft e)
    (restriction : ∀ x : ↑(globalSectionsOverField k s (sheafDual (canonicalBundle s))),
      sectionsOverFieldRestrict K t (sheafDual (canonicalBundle t)) (le_top : V ≤ ⊤) (E (1 ⊗ₜ[k] x)) =
        p (1 ⊗ₜ[k] sectionsOverFieldRestrict k s (sheafDual (canonicalBundle s)) (le_top : U ≤ ⊤) x)) :
    ((fixedCompleteBaseIdeal (sheafDual (canonicalBundle s))).ideal ⟨U,hU⟩).map φ =
      (fixedCompleteBaseIdeal (sheafDual (canonicalBundle t))).ideal ⟨V,hV⟩ := by
  letI := (openCoeffHom s U).hom.toAlgebra
  letI := (openCoeffHom t V).hom.toAlgebra
  let A := sheafDual (canonicalBundle s)
  let B := sheafDual (canonicalBundle t)
  let lo := completeAffineEvaluation s U hU
  let hi := completeAffineEvaluation t V hV
  let I₀ := (fixedCompleteBaseIdeal A).ideal ⟨U,hU⟩
  let I₁ := (fixedCompleteBaseIdeal B).ideal ⟨V,hV⟩
  let r : Γ(X,U) →+* Γ(Y,V) := CoefficientChange.ringMap e
  have one (x : ↑(globalSectionsOverField k s A)) :
      hi (E (1 ⊗ₜ[k] x)) = CoefficientChange.onDual e (lo x) :=
    completeAffineEvaluation_one_of_restriction s t U hU V hV ft e E p chartEq restriction x
  have compare (J : Ideal Γ(Y,V)) : I₁ ≤ J ↔ I₀ ≤ J.comap r := by
    have up : I₁ ≤ J ↔
        ∀ (y : ↑(globalSectionsOverField K t B)) (w : openThreeForms t V), hi y w ∈ J :=
      completeAffineBase_le_iff t V hV J
    have through :
        (∀ (y : ↑(globalSectionsOverField K t B)) (w : openThreeForms t V), hi y w ∈ J) ↔
        ∀ (x : ↑(globalSectionsOverField k s A)) (w : openThreeForms s U), r (lo x w) ∈ J :=
      complete_values_ideal_iff e lo hi E one J
    have down : I₀ ≤ J.comap r ↔
        ∀ (x : ↑(globalSectionsOverField k s A)) (w : openThreeForms s U), r (lo x w) ∈ J :=
      completeAffineBase_le_iff s U hU (J.comap r)
    exact up.trans (through.trans down.symm)
  have computed : I₀.map r = I₁ :=
    le_antisymm (Ideal.map_le_iff_le_comap.mpr ((compare I₁).mp le_rfl))
      ((compare (I₀.map r)).mpr Ideal.le_comap_map)
  have renamed : I₀.map φ = I₀.map r := congrArg (fun f : Γ(X,U) →+* Γ(Y,V) => I₀.map f) coeff.symm
  exact renamed.trans computed

end FanoThreefolds.PanelE.PointProjAtlas
