import FanoThreefolds.PanelEPointProjAtlas
import FanoThreefolds.PanelEPointPresentedChart

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial
open Stacks.ProjectiveChart Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open scoped TensorProduct

namespace FanoThreefolds.PanelE.PointProjAtlas

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k] {n m : ℕ}

/-- Setting one coordinate equal to one commutes with arbitrary coefficient maps,
including maps between fields in different universes. -/
theorem map_dehom {K : Type v} [Field K] (f : k →+* K) (a : Fin (n+1)) (p : MvPolynomial (Fin (n+1)) k) :
    MvPolynomial.map f (dehomCoeff k a p) = dehomCoeff K a (MvPolynomial.map f p) := by
  have eqn : (MvPolynomial.map f).comp (dehomCoeff k a) =
      (dehomCoeff K a).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [dehomCoeff_eq_aeval]
    · intro b
      cases h : finSuccEquiv' a b <;> simp [dehomCoeff_eq_aeval, h]
  exact DFunLike.congr_fun eqn p

variable (d : Fin m → ℕ) (F : ∀ a, polyGrading k n (d a))

def extendForms {K : Type v} [Field K] (f : k →+* K) (a : Fin m) : polyGrading K n (d a) :=
  ⟨MvPolynomial.map f (F a).val, (F a).property.map f⟩

abbrev chartSections (a : Fin (n+1)) :=
  Γ(AlgebraicGeometry.Proj (quotientGrading (equationsIdeal d F)),
    subschemeChart (quotientInclusion (equationsIdeal d F)) a)

abbrev sourcePresentation (a : Fin (n+1)) : MvPolynomial (Fin n) k →+* chartSections d F a :=
  chartPresentation (quotientInclusion (equationsIdeal d F)) a

/-- This coefficient algebra is the one induced by the structure map to `Spec k`,
as witnessed by the following equation. -/
def chartAlgebra (a : Fin (n+1)) : Algebra k (chartSections d F a) :=
  ((sourcePresentation d F a).comp MvPolynomial.C).toAlgebra

attribute [local instance] chartAlgebra

theorem chartAlgebra_overField (a : Fin (n+1)) (c : k) :
    algebraMap k (chartSections d F a) c =
      (((quotientInclusion (equationsIdeal d F)) ≫
        Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k n).appLE ⊤ _ le_top).hom
        ((Scheme.ΓSpecIso (.of k)).inv.hom c) :=
  chartPresentation_C (quotientInclusion (equationsIdeal d F)) a c

def chartSectionsAlgEquiv (a : Fin (n+1)) :
    (MvPolynomial (Fin n) k ⧸ chartEquations d F a) ≃ₐ[k] chartSections d F a :=
  { chartSectionsEquiv d F a with commutes' := fun _ => rfl }

private theorem chartSectionsAlgEquiv_mk (i : Fin (n+1)) (p : MvPolynomial (Fin n) k) :
    chartSectionsAlgEquiv d F i (Ideal.Quotient.mk _ p) = sourcePresentation d F i p :=
  chartSectionsEquiv_mk d F i p

private theorem chartSectionsAlgEquiv_symm_presentation (i : Fin (n+1)) (p : MvPolynomial (Fin n) k) :
    (chartSectionsAlgEquiv d F i).symm (sourcePresentation d F i p) = Ideal.Quotient.mk _ p :=
  (chartSectionsAlgEquiv d F i).symm_apply_eq.mpr (chartSectionsAlgEquiv_mk d F i p).symm

section PresentationMaps

variable {R : Type*} {S : Type*} [Field R] [Field S] [Algebra R S]
  {A : Type*} {A' : Type*} {B : Type*} {B' : Type*} {C : Type*}
  [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] [CommRing C]
  [Algebra R A] [Algebra R A'] [Algebra S B] [Algebra S B'] [Algebra S C]

private def composePresentationMaps (u : A ≃ₐ[R] A') (v : S ⊗[R] A' ≃ₐ[S] B)
    (w : B ≃ₐ[S] B') (e : B' ≃ₐ[S] C) : S ⊗[R] A ≃ₐ[S] C :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) u).trans (v.trans (w.trans e))

private theorem composePresentationMaps_one (u : A ≃ₐ[R] A') (v : S ⊗[R] A' ≃ₐ[S] B)
    (w : B ≃ₐ[S] B') (e : B' ≃ₐ[S] C) {a : A} {a' : A'} {b : B} {b' : B'} {c : C}
    (hu : u a = a') (hv : v (1 ⊗ₜ[R] a') = b) (hw : w b = b') (he : e b' = c) :
    composePresentationMaps u v w e (1 ⊗ₜ[R] a) = c := by
  simp only [composePresentationMaps,AlgEquiv.trans_apply,Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul,AlgEquiv.coe_toAlgHom]
  change e (w (v ((1 : S) ⊗ₜ[R] u a))) = c
  rw [hu,hv,hw,he]

end PresentationMaps

variable (K : Type v) [Field K] [Algebra k K]

private theorem extendedChartEquations (a : Fin (n+1)) :
    Ideal.span (Set.range fun l => MvPolynomial.map (algebraMap k K) (dehomCoeff k a (F l).val)) =
      chartEquations d (extendForms d F (algebraMap k K)) a := by
  simp only [map_dehom, chartEquations, extendForms]

private theorem presented_one_mk (f : Fin m → MvPolynomial (Fin n) k)
    (p : MvPolynomial (Fin n) k) :
    pointBase_presentedChartEquiv K f (1 ⊗ₜ[k] Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k K) p) :=
  (pointBase_presentedChartEquiv_tmul_mk K f 1 p).trans
    (congrArg (Ideal.Quotient.mk _) (one_smul K _))

/-- Base change on the actual coordinate rings of the two Projs, in their respective
universes. The second comparison uses the same dehomogenized equations. -/
def chartScalarExtension (a : Fin (n+1)) :
    K ⊗[k] chartSections d F a ≃ₐ[K] chartSections d (extendForms d F (algebraMap k K)) a :=
  composePresentationMaps (chartSectionsAlgEquiv d F a).symm
    (pointBase_presentedChartEquiv K (fun l => dehomCoeff k a (F l).val))
    (Ideal.quotientEquivAlgOfEq K (extendedChartEquations d F K a))
    (chartSectionsAlgEquiv d (extendForms d F (algebraMap k K)) a)

set_option maxHeartbeats 400000 in
theorem chartScalarExtension_one_presentation (a : Fin (n+1)) (p : MvPolynomial (Fin n) k) :
    chartScalarExtension d F K a (1 ⊗ₜ[k] sourcePresentation d F a p) =
      sourcePresentation d (extendForms d F (algebraMap k K)) a (MvPolynomial.map (algebraMap k K) p) :=
  composePresentationMaps_one (chartSectionsAlgEquiv d F a).symm
    (pointBase_presentedChartEquiv K (fun l => dehomCoeff k a (F l).val))
    (Ideal.quotientEquivAlgOfEq K (extendedChartEquations d F K a))
    (chartSectionsAlgEquiv d (extendForms d F (algebraMap k K)) a)
    (chartSectionsAlgEquiv_symm_presentation d F a p)
    (presented_one_mk K (fun l => dehomCoeff k a (F l).val) p)
    (Ideal.quotientEquivAlgOfEq_mk K (extendedChartEquations d F K a) _)
    (chartSectionsAlgEquiv_mk d (extendForms d F (algebraMap k K)) a _)

def chartCoeffMap (a : Fin (n+1)) :
    chartSections d F a →+* chartSections d (extendForms d F (algebraMap k K)) a :=
  (chartScalarExtension d F K a).toRingHom.comp
    (Algebra.TensorProduct.includeRight : chartSections d F a →ₐ[k] K ⊗[k] chartSections d F a).toRingHom

theorem chartCoeffMap_presentation (a : Fin (n+1)) (p : MvPolynomial (Fin n) k) :
    chartCoeffMap d F K a (sourcePresentation d F a p) =
      sourcePresentation d (extendForms d F (algebraMap k K)) a (MvPolynomial.map (algebraMap k K) p) :=
  chartScalarExtension_one_presentation d F K a p

theorem chartCoeffMap_ratio (a b : Fin (n+1)) :
    chartCoeffMap d F K a (coordRatio (quotientInclusion (equationsIdeal d F)) a b) =
      coordRatio (quotientInclusion (equationsIdeal d (extendForms d F (algebraMap k K)))) a b := by
  change chartCoeffMap d F K a (sourcePresentation d F a _) = _
  rw [chartCoeffMap_presentation, map_dehom, MvPolynomial.map_X] <;> rfl

end FanoThreefolds.PanelE.PointProjAtlas
