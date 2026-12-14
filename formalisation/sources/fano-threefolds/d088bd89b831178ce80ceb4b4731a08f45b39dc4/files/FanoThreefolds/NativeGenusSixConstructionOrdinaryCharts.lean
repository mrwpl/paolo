import FanoThreefolds.PanelBGrassmannianSmoothCriterion
import FanoThreefolds.NativeGenusNineConstructionPresentation

open AlgebraicGeometry CategoryTheory MvPolynomial
open FanoThreefolds.PanelB FanoThreefolds.PanelB.Plucker
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveChart

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

/-- Grassmannian section by three actual equations of prescribed degrees. -/
noncomputable def mixedIdeal (d : Fin 3 → ℕ) (F : ∀ i, polyGrading k 9 (d i)) :
    (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData :=
  pluckerIdeal k ⊔ ⨆ i, formIdeal k (d i) (F i)

noncomputable def sixReduction (k : Type u) [Field k] (j : Fin 10) :
    MvPolynomial (Fin 9) k →ₐ[k] MvPolynomial (Fin 6) k :=
  (sixVariableEquiv k j).toAlgHom.comp (chartMap k j)

noncomputable def sixForm (j : Fin 10) (F : MvPolynomial (Fin 10) k) : MvPolynomial (Fin 6) k :=
  sixReduction k j (dehomCoeff k j F)

private theorem mixed_kernel (d : Fin 3 → ℕ) (F : ∀ i, polyGrading k 9 (d i)) (j : Fin 10) :
    RingHom.ker (chartPresentation (mixedIdeal d F).subschemeι j) =
      RingHom.ker (chartMap k j).toRingHom ⊔ Ideal.span (Set.range fun i => dehomCoeff k j (F i).val) := by
  let degree : Fin 5 ⊕ Fin 3 → ℕ := Sum.elim (fun _ => 2) d
  let forms : ∀ i, polyGrading k 9 (degree i) := fun i => match i with
    | .inl a => pluckerQuadrics k a
    | .inr b => F b
  have cut : (⨆ i, formIdeal k (degree i) (forms i)) = mixedIdeal d F := by
    rw [iSup_sum]
    rfl
  rw [chartMap_kernel, plucker_chartKernel, ← cut, forms_chartKernel]
  simp only [Ideal.span_range_eq_iSup, iSup_sum] <;> rfl

private theorem sixReduction_kernel (j : Fin 10) :
    RingHom.ker (sixReduction k j).toRingHom = RingHom.ker (chartMap k j).toRingHom := by
  ext z
  change sixVariableEquiv k j (chartMap k j z) = 0 ↔ chartMap k j z = 0
  constructor
  · intro h
    exact (sixVariableEquiv k j).injective (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]

/-- Coordinate algebra of the actual section on each Plücker chart, including
the coefficient-field map and the full ideal of all three dehomogenized equations. -/
theorem mixedChart (d : Fin 3 → ℕ) (F : ∀ i, polyGrading k 9 (d i)) (j : Fin 10) :
    let A := MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range fun i => sixForm j (F i).val)
    let v := (mixedIdeal d F).subschemeι
    ∃ e : A ≃+* Γ((mixedIdeal d F).subscheme, subschemeChart v j),
      ∀ a : k, e (algebraMap k A a) = chartPresentation v j (C a) := by
  let v := (mixedIdeal d F).subschemeι
  let R := sixReduction k j
  let I := Ideal.span (Set.range fun i => sixForm j (F i).val)
  let J := Ideal.span (Set.range fun i => dehomCoeff k j (F i).val)
  let A := MvPolynomial (Fin 6) k ⧸ I
  let f := (Ideal.Quotient.mk I).comp R.toRingHom
  have onto : Function.Surjective R := (sixVariableEquiv k j).surjective.comp (sectionChartMap_surjective k j)
  have after : J.map R.toRingHom = I := by
    rw [show J = Ideal.span (Set.range fun i => dehomCoeff k j (F i).val) from rfl, Ideal.map_span,
      ← Set.range_comp]
    rfl
  have baseKernel : RingHom.ker R.toRingHom = RingHom.ker (chartMap k j).toRingHom := sixReduction_kernel j
  have ker : RingHom.ker f = RingHom.ker (chartPresentation v j) := by
    change RingHom.ker ((Ideal.Quotient.mk I).comp R.toRingHom) = _
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← after, Ideal.comap_map_of_surjective' R.toRingHom onto J,
      mixed_kernel d F j, baseKernel, sup_comm]
  obtain ⟨e, agree⟩ := GenusNine.exists_presentation_equiv f (chartPresentation v j)
    (Ideal.Quotient.mk_surjective.comp onto) (chartPresentation_surjective v j) ker
  refine ⟨e, fun a => ?_⟩
  have vC : f (C a) = algebraMap k A a := congrArg (Ideal.Quotient.mk I) (R.commutes a)
  exact (congrArg e vC.symm).trans (agree (C a))

/-- Smoothness and expected dimension on the projective section force a nonzero
three-by-three Jacobian minor at every original-field point of each Plücker chart. -/
theorem mixed_minor_of_smooth (d : Fin 3 → ℕ) (F : ∀ i, polyGrading k 9 (d i))
    [Smooth ((mixedIdeal d F).subschemeι ≫ projToSpecCoeff k 9)]
    (dim : topologicalKrullDim (mixedIdeal d F).subscheme ≤ 3)
    (j : Fin 10) (x : Fin 6 → k) (zeros : ∀ i, eval x (sixForm j (F i).val) = 0) :
    ∃ z : Fin 3 ↪ Fin 6, (Matrix.of fun a b : Fin 3 => eval x (pderiv (z a) (sixForm j (F b).val))).det ≠ 0 := by
  let v := (mixedIdeal d F).subschemeι
  let U := subschemeChart v j
  let s := v ≫ projToSpecCoeff k 9
  let f := fun i => sixForm j (F i).val
  let A := MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f)
  let ψ := (s.appLE ⊤ U le_top).hom
  let γ : k ≃+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  obtain ⟨E, pins⟩ := mixedChart d F j
  have structureMap : E.symm.toRingHom.comp (ψ.comp γ.toRingHom) = algebraMap k A := by
    ext a
    change E.symm (ψ (γ a)) = algebraMap k A a
    apply E.injective
    rw [RingEquiv.apply_symm_apply]
    exact (chartPresentation_C v j a).symm.trans (pins a).symm
  have rings := RingHom.Smooth.respectsIso.1 _ E.symm (RingHom.Smooth.respectsIso.2 _ γ
    (s.smooth_appLE (isAffineOpen_top _) (isAffineOpen_subschemeChart v j) le_top))
  rw [structureMap, RingHom.smooth_algebraMap] at rings
  have upper : ringKrullDim A ≤ 3 := by
    rw [ringKrullDim_eq_of_ringEquiv E, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have iso := (isAffineOpen_subschemeChart v j).isoSpec.hom.homeomorph
    change topologicalKrullDim (Spec Γ(_,U)) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ iso.isHomeomorph]
    exact U.isOpen.isOpenEmbedding_subtypeVal.isInducing.topologicalKrullDim_le.trans dim
  exact affineThreeCut_exists_minor_of_smooth f rings upper x zeros

end FanoThreefolds.PanelE.GenusSix.Ordinary

