import FanoThreefolds.APIGenusEightConstructionUnit15
import FanoThreefolds.APIGenusEightConstructionUnit41

/-! Local presentations of the literal equations, independent of the construction
of the morphism from the native Grassmannian. -/
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
set_option Elab.async false
variable {k : Type u} [Field k]

noncomputable abbrev quadIdeal (k : Type u) [Field k] (t : Fin 15) := Ideal.span (Set.range fun i => dehomCoeff k t (rawFamily k i).val)

theorem minorSubst_kernel (k : Type u) [Field k] (t : Fin 15) : RingHom.ker (minorSubst k t).toRingHom = quadIdeal k t :=
  minorSubst_kernel_of_eval k t (fun i => (rawFamily k i).val) (fun φ i => eval_rawFamily φ i)

theorem form_on_pivot (t : Fin 15) {d : ℕ} (F : polyGrading k 14 d) :
    (rawFormIdeal k d F).ideal (pivotOpen k t) = Ideal.span {sectionsChartEquiv k t (dehomCoeff k t F.val)} := by
  rw [← Scheme.IdealSheafData.ker_subschemeι (rawFormIdeal k d F), Scheme.Hom.ker_apply]
  exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F _ (Scheme.IdealSheafData.ker_subschemeι _) t

private theorem grassmann_on_pivot (t : Fin 15) : (rawGrass k).ideal (pivotOpen k t) =
    (RingHom.ker (minorSubst k t).toRingHom).map (sectionsChartEquiv k t).toRingHom :=
  grassmann_value_of_quadrics (fun i => rawFormIdeal k 2 (rawFamily k i))
    (fun i => dehomCoeff k t (rawFamily k i).val) t (fun i => form_on_pivot t _) (minorSubst_kernel k t)

noncomputable abbrev cutIdeal {ι : Type*} (L : ι → polyGrading k 14 1) :=
  rawGrass k ⊔ ⨆ i, rawFormIdeal k 1 (L i)

theorem family_kernel {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 14))
    [IsClosedImmersion j] {ι : Type*} (d : ι → ℕ) (F : ∀ i, polyGrading k 14 (d i))
    (ker : j.ker = ⨆ i, rawFormIdeal k (d i) (F i)) (t : Fin 15) :
    RingHom.ker (chartPresentation j t) = Ideal.span (Set.range fun i => dehomCoeff k t (F i).val) :=
  family_kernel_of_values j _ _ t ker (fun i => form_on_pivot t (F i))

theorem cut_kernel {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 14))
    [IsClosedImmersion j] {ι : Type*} (L : ι → polyGrading k 14 1) (ker : j.ker = cutIdeal L) (t : Fin 15) :
    RingHom.ker (cutMap L t) = RingHom.ker (chartPresentation j t) :=
  cut_kernel_of_values j L (rawGrass k) (fun i => rawFormIdeal k 1 (L i)) ker t
    (grassmann_on_pivot t) (fun i => form_on_pivot t (L i))

noncomputable def cutChartEquiv {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 14))
    [IsClosedImmersion j] {ι : Type*} (L : ι → polyGrading k 14 1) (ker : j.ker = cutIdeal L) (t : Fin 15) :
    (MvPolynomial (Vars.{u} t) k ⧸ Ideal.span (Set.range fun i => minorSubst k t (dehomCoeff k t (L i).val))) ≃+*
      Γ(Y,subschemeChart j t) :=
  samePresentation (cutMap L t) (chartPresentation j t)
    (Ideal.Quotient.mk_surjective.comp (minorSubst_surjective k t)) (chartPresentation_surjective _ t) (cut_kernel j L ker t)

private theorem ambient_kernel (t : Fin 15) : RingHom.ker (minorSubst k t).toRingHom = RingHom.ker (chartPresentation (rawGrass k).subschemeι t) :=
  (kernel_of_pivot_value _ t _ ((congrArg (·.ideal (pivotOpen k t)) (Scheme.IdealSheafData.ker_subschemeι (rawGrass k))).trans (grassmann_on_pivot t))).symm

noncomputable def ambientChartEquiv (k : Type u) [Field k] (t : Fin 15) : MvPolynomial (Vars.{u} t) k ≃+*
    Γ((rawGrass k).subscheme,subschemeChart (rawGrass k).subschemeι t) :=
  samePresentation (minorSubst k t).toRingHom _ (minorSubst_surjective k t) (chartPresentation_surjective _ t) (ambient_kernel t)

theorem ambientChartEquiv_apply (k : Type u) [Field k] (t : Fin 15) (v : MvPolynomial (Fin 14) k) :
    ambientChartEquiv k t (minorSubst k t v) = chartPresentation (rawGrass k).subschemeι t v :=
  samePresentation_apply _ _ (minorSubst_surjective k t) (chartPresentation_surjective _ t) (ambient_kernel t) v

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
