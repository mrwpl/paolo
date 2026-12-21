import FanoThreefolds.NativeGenusBoundScrollEvaluation
import FanoThreefolds.NativeGenusBoundConicStandard
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens

/-! The curve with affine coordinates (t,t⁵) on the actual exceptional
scroll. On the chart where the second conic coordinate is one the three
linear coordinates are −1−t², 1, t. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.ProjectiveFromSections (resO)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {S Y Z : Scheme.{u}}

theorem ChartRead.cartesian {f : Y ⟶ Spec (.of k)} {g : Z ⟶ Spec (.of k)}
    {p : S ⟶ Y} {r : S ⟶ Z} (sq : IsPullback p r f g)
    {V : Y.Opens} {W : Z.Opens} (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    (a : ChartRead f V) (b : ChartRead g W) :
    let U := p ⁻¹ᵁ V ⊓ r ⁻¹ᵁ W
    ∃ c : ChartRead (p ≫ f) U,
      (∀ x : Γ(Y, V), c.ev (p.appLE V U inf_le_left x) = a.ev x) ∧
      (∀ y : Γ(Z, W), c.ev (r.appLE W U inf_le_right y) = b.ev y) := by
  let U := p ⁻¹ᵁ V ⊓ r ⁻¹ᵁ W
  have h : IsPushout (f.appLE ⊤ V le_top) (g.appLE ⊤ W le_top)
      (p.appLE V U inf_le_left) (r.appLE W U inf_le_right) :=
    isPushout_appLE_of_isPullback sq (isAffineOpen_top _) hv le_top hw le_top (U' := U) rfl
  let A : Γ(Y, V) ⟶ CommRingCat.of (Polynomial k) := CommRingCat.ofHom a.ev
  let B : Γ(Z, W) ⟶ CommRingCat.of (Polynomial k) := CommRingCat.ofHom b.ev
  have tri : f.appLE ⊤ V le_top ≫ A = g.appLE ⊤ W le_top ≫ B := by
    apply (cancel_epi (Scheme.ΓSpecIso (.of k)).inv).mp
    exact CommRingCat.hom_ext (RingHom.ext fun c => (a.base c).trans (b.base c).symm)
  let F := h.desc A B tri
  have left (x : Γ(Y, V)) : F.hom (p.appLE V U inf_le_left x) = a.ev x :=
    ConcreteCategory.congr_hom (h.inl_desc A B tri) x
  have right (y : Γ(Z, W)) : F.hom (r.appLE W U inf_le_right y) = b.ev y :=
    ConcreteCategory.congr_hom (h.inr_desc A B tri) y
  refine ⟨⟨F.hom,?_⟩,left,right⟩
  intro c
  have eq : f.appLE ⊤ V le_top ≫ p.appLE V U inf_le_left = (p ≫ f).appLE ⊤ U le_top :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  let d := (Scheme.ΓSpecIso (.of k)).inv c
  exact (congrArg F.hom (ConcreteCategory.congr_hom eq.symm d)).trans
    ((left (f.appLE ⊤ V le_top d)).trans (a.base c))

private theorem mark_zero {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (a b c : A) (t : B) (ha : f a = -1-t^2) (hb : f b = 1) (hc : f c = t) :
    f (a*b + b^2 + c^2) = 0 := by
  rw [map_add,map_add,map_mul,map_pow,map_pow,ha,hb,hc]
  ring

private theorem scroll_conic_read (k : Type u) [Field k] :
    let i := (standard k).subschemeι
    let V := subschemeChart i (1 : Fin 3)
    ∃ a : ChartRead (i ≫ projToSpecCoeff k 2) V,
      a.ev (coordRatio i 1 0) = -1-Polynomial.X^2 ∧
      a.ev (coordRatio i 1 2) = Polynomial.X := by
  let i := (standard k).subschemeι
  let j : Fin 3 := 1
  let V := subschemeChart i j
  let U : (AlgebraicGeometry.Proj (polyGrading k 2)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 2) (X j),isAffineOpen_basicOpen_X (R := k) j⟩
  let d := dehomCoeff k j
  let h := chartPresentation i j
  have ker : RingHom.ker h = Ideal.span {d (markingConic k).val} := by
    apply ker_chartPresentation_of_ker_app i j
    change RingHom.ker ((standard k).subschemeι.app U.1).hom = _
    rw [← Scheme.Hom.ker_apply,Scheme.IdealSheafData.ker_subschemeι]
    exact equationIdeal_chart j (markingConic k)
  let t : Polynomial k := Polynomial.X
  let v : Fin 2 → Polynomial k := ![-1-t^2,t]
  let e : MvPolynomial (Fin 2) k →+* Polynomial k := (MvPolynomial.aeval v).toRingHom
  have x₀ : e (d (X 0)) = -1-t^2 :=
    (congrArg e (dehomCoeff_X_succAbove k j 0)).trans (MvPolynomial.aeval_X v 0)
  have x₁ : e (d (X 1)) = 1 :=
    (congrArg e (dehomCoeff_X_self k j)).trans e.map_one
  have x₂ : e (d (X 2)) = t :=
    (congrArg e (dehomCoeff_X_succAbove k j 1)).trans (MvPolynomial.aeval_X v 1)
  have le : RingHom.ker h ≤ RingHom.ker e := by
    rw [ker,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact mark_zero (e.comp d) (X 0) (X 1) (X 2) t x₀ x₁ x₂
  have onto := chartPresentation_surjective i j
  let z : Γ((standard k).subscheme,V) →+* Polynomial k :=
    h.liftOfSurjective onto ⟨e,le⟩
  have ze (x) : z (h x) = e x := h.liftOfSurjective_comp_apply onto ⟨e,le⟩ x
  refine ⟨⟨z,?_⟩,(ze _).trans x₀,(ze _).trans x₂⟩
  intro c
  exact (congrArg z (chartPresentation_C i j c).symm).trans
    ((ze _).trans (MvPolynomial.aeval_C v c))

private theorem scroll_line_read (k : Type u) [Field k] :
    let W := Proj.basicOpen (polyGrading k 1) (X (0 : Fin 2))
    ∃ b : ChartRead (projToSpecCoeff k 1) W,
      b.ev (sectionsChartEquiv k (0 : Fin 2) (dehomCoeff k (0 : Fin 2) (X 1))) =
        Polynomial.X^5 := by
  let v : Fin 1 → Polynomial k := fun _ => Polynomial.X^5
  let e : MvPolynomial (Fin 1) k →+* Polynomial k := (MvPolynomial.aeval v).toRingHom
  let h := sectionsChartEquiv k (0 : Fin 2)
  let z := e.comp h.symm.toRingHom
  have ze (x) : z (h x) = e x := congrArg e (h.symm_apply_apply x)
  refine ⟨⟨z,?_⟩,?_⟩
  · intro c
    exact (congrArg z (sectionsChartEquiv_C k (0 : Fin 2) c).symm).trans
      ((ze _).trans (MvPolynomial.aeval_C v c))
  · exact (ze _).trans ((congrArg e (dehomCoeff_X_succAbove k (0 : Fin 2) 0)).trans
      (MvPolynomial.aeval_X v 0))

theorem scroll_chart (p : S ⟶ (standard k).subscheme)
    (r : S ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (sq : IsPullback p r ((standard k).subschemeι ≫ projToSpecCoeff k 2) (projToSpecCoeff k 1)) :
    let i := (standard k).subschemeι
    let U := subschemeChart (p ≫ i) (1 : Fin 3) ⊓ subschemeChart r (0 : Fin 2)
    ∃ c : ChartRead (p ≫ i ≫ projToSpecCoeff k 2) U,
      c.ev (resO (show U ≤ _ from inf_le_left) (coordRatio (p ≫ i) 1 0)) =
        -1-Polynomial.X^2 ∧
      c.ev (resO (show U ≤ _ from inf_le_left) (coordRatio (p ≫ i) 1 2)) =
        Polynomial.X ∧
      c.ev (resO (show U ≤ _ from inf_le_right) (coordRatio r 0 1)) = Polynomial.X^5 := by
  let i := (standard k).subschemeι
  obtain ⟨a,x₀,x₂⟩ := scroll_conic_read k
  obtain ⟨b,z⟩ := scroll_line_read k
  obtain ⟨c,l,h⟩ := ChartRead.cartesian sq (isAffineOpen_subschemeChart i (1 : Fin 3))
    (isAffineOpen_basicOpen_X (R := k) (0 : Fin 2)) a b
  exact ⟨c,(l (coordRatio i 1 0)).trans x₀,(l (coordRatio i 1 2)).trans x₂,
    (h _).trans z⟩

end FanoThreefolds.PanelE.GenusBound.Conic
