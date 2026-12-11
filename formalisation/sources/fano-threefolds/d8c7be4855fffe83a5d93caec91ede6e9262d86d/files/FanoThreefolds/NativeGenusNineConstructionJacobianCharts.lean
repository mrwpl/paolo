import FanoThreefolds.NativeGenusNineConstructionChooseFlag
import FanoThreefolds.NativeGenusNineConstructionCutCharts
import FanoThreefolds.NativeGenusNineConstructionExchange
import FanoThreefolds.NativeGenusNineConstructionPresentation
import FanoThreefolds.NativeGenusNineConstructionSectionCover

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelB.LinearSection (One linearPart)
open FanoThreefolds.PanelE.API20261208.GenusEight
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (Lin)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.GenusNine.LinearAmbient
open Transversal (openChart chartIndex)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]
noncomputable def evaluateRow (m : Fin 3 → Bool) : Lin k →ₗ[k] MvPolynomial Vars.{u} k :=
  (exchange m).toLinearMap.comp
    (((aeval (fun v => (finSuccEquiv' (chartIndex m) v).elim 1 (X (R := k)))) :
      MvPolynomial (Fin 14) k →ₐ[k] MvPolynomial (Fin 13) k).toLinearMap.comp
      ((polyGrading k 13 1).subtype.comp (linearPart (coordinates k))))

theorem evaluateRow_eq (m : Fin 3 → Bool) (l : Lin k) :
    evaluateRow m l = exchange m (dehomCoeff k (chartIndex m) ((linearPart (coordinates k)) l).val) := by
  rw [dehomCoeff_eq_aeval]
  rfl

theorem restrictedEquation_eq (l : Lin k) :
    restrictedEquation l = hyperplaneIdeal k (linearPart (coordinates k) l) :=
  FanoThreefolds.PanelB.LinearSection.equation_comap (coordinates k) (coordinates_span k) l

variable {n : ℕ} (L : Fin n → Lin k)
def regularRows : Prop := ∀ m : Fin 3 → Bool, Jets.Full ((evaluateRow m) ∘ L)

noncomputable def quotientMap (m : Fin 3 → Bool) :
    MvPolynomial (Fin 13) k →+* Jets.Ring (evaluateRow m ∘ L) :=
  (Ideal.Quotient.mk _).comp (exchange m).toRingHom

variable {Y : Scheme.{u}} (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion j]
    (ker : j.ker = cutFamily L)

include ker in
theorem cut_chart_kernel (m : Fin 3 → Bool) :
    RingHom.ker (quotientMap L m) = RingHom.ker (chartPresentation j (chartIndex m)) := by
  let t := chartIndex m
  let rows := (linearPart (coordinates k)) ∘ L
  have ker13 : j.ker = lagrangianIdeal k ⊔ ⨆ i, hyperplaneIdeal k (rows i) := by
    simpa only [cutFamily, restrictedEquation_eq, rows, Function.comp_apply] using ker
  have eqn := linearCut_kernel rows (lagrangianIdeal k) t j ker13
  have image : (ambientLinearIdeal rows t).map (exchange m).toRingHom =
      Ideal.span (Set.range (evaluateRow m ∘ L)) := by
    rw [ambientLinearIdeal, Ideal.map_span, ← Set.range_comp]
    apply congrArg (fun f : Fin n → MvPolynomial Vars.{u} k => Ideal.span (Set.range f))
    funext i
    exact (evaluateRow_eq m (L i)).symm
  have same : RingHom.ker (exchange (k := k) m).toRingHom =
      RingHom.ker (chartPresentation (lagrangianIdeal k).subschemeι t) := by
    ext p
    let e := (Transversal.cellRing k m).trans (renameEquiv k Equiv.ulift.symm).toRingEquiv
    let x : Γ((lagrangianIdeal k).subscheme,openChart k m) :=
      chartPresentation (lagrangianIdeal k).subschemeι (chartIndex m) p
    exact e.map_eq_zero_iff (x := x)
  rw [quotientMap, ← RingHom.comap_ker, Ideal.mk_ker, ← image,
    Ideal.comap_map_of_surjective' (exchange (k := k) m).toRingHom
      (exchange_surj m) (ambientLinearIdeal rows t), same, eqn, sup_comm]

include ker in
private theorem cut_chart_comparison (m : Fin 3 → Bool) :
    ∃ e : Jets.Ring (evaluateRow m ∘ L) ≃+* Γ(Y, subschemeChart j (chartIndex m)),
      ∀ p : MvPolynomial (Fin 13) k, e (quotientMap L m p) = chartPresentation j (chartIndex m) p :=
  exists_presentation_equiv (quotientMap L m) (chartPresentation j _)
    (Ideal.Quotient.mk_surjective.comp (exchange_surj m)) (chartPresentation_surjective _ _)
    (cut_chart_kernel L j ker m)

noncomputable def cut_chart (m : Fin 3 → Bool) :
    Jets.Ring (evaluateRow m ∘ L) ≃+* Γ(Y, subschemeChart j (chartIndex m)) :=
  (cut_chart_comparison L j ker m).choose

theorem cut_chart_over (m : Fin 3 → Bool) :
    ((j ≫ projToSpecCoeff k 13).appLE ⊤ (subschemeChart j (chartIndex m)) le_top).hom.comp
        (Jets.coeffEquiv k).toRingHom =
      (cut_chart L j ker m).toRingHom.comp (algebraMap k (Jets.Ring (evaluateRow m ∘ L))) := by
  apply RingHom.ext
  intro a
  have h : quotientMap L m (C a) = algebraMap k (Jets.Ring (evaluateRow m ∘ L)) a :=
    congrArg (Ideal.Quotient.mk _) ((exchange m).commutes a)
  exact (chartPresentation_C j _ a).symm.trans
    (((cut_chart_comparison L j ker m).choose_spec (C a)).symm.trans
      (congrArg (cut_chart L j ker m) h))

include ker in
theorem cut_chart_cover :
    (⨆ m : Fin 3 → Bool, subschemeChart j (chartIndex m)) = ⊤ := by
  apply Transversal.linearSection_chart_cover
  rw [ker]
  exact le_sup_left

include ker in
theorem regularRows_of_smooth {d : ℕ} (cnt : d+n=6) (s : Smooth (j ≫ projToSpecCoeff k 13))
    (dim : topologicalKrullDim Y ≤ d) : regularRows L := by
  letI := s
  intro m
  exact Jets.full_of_affine_expected (j ≫ projToSpecCoeff k 13) _ _ (cut_chart L j ker m)
    (cut_chart_over L j ker m) (isAffineOpen_subschemeChart j (chartIndex m))
    (((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 6)).trans cnt.symm) dim

include ker in
theorem smooth_of_regularRows [IsAlgClosed k] (h : regularRows L) :
    SmoothOfRelativeDimension (6-n) (j ≫ projToSpecCoeff k 13) := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension (6-n))
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (6-n)))
    (fun m => ⟨subschemeChart j (chartIndex m), isAffineOpen_subschemeChart j _⟩)
    (cut_chart_cover L j ker) fun m => ?_
  have card : Nat.card Vars.{u} = 6 := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 6)
  exact card ▸ Jets.locally_of_affine_full (j ≫ projToSpecCoeff k 13) _ _ (cut_chart L j ker m)
    (cut_chart_over L j ker m) (h m)

include ker in
theorem flag_exists_of_expected [IsAlgClosed k] [CharZero k] {d : ℕ} (cnt : d+n=6)
    (s : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim Y ≤ d) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ AlgebraicGeometry.Proj (polyGrading k 13)),
      IsClosedImmersion i ∧ i.ker = cutFamily L ∧
        SmoothFlag ((lagrangianIdeal k).subschemeι ≫ inclusion k) 6 (i ≫ inclusion k) (6-n) := by
  apply choose_smooth_flag (@regularRows k _) _ _ L (regularRows_of_smooth L j ker cnt s dim) (by omega)
  · intro m l good
    exact Jets.simultaneous_shortening (fun _ : Fin 3 → Bool => Vars.{u}) evaluateRow l good
  · intro m l good Z f cf he
    exact smooth_of_regularRows l f he good

end FanoThreefolds.PanelE.GenusNine.LinearAmbient
