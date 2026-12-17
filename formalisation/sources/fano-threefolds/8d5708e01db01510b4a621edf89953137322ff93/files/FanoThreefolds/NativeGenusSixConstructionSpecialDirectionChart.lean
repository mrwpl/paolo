import FanoThreefolds.NativeGenusSixConstructionSpecialQuadraticAlgebra
import FanoThreefolds.NativeGenusSixConstructionRelativePolynomial
import FanoThreefolds.NativeGenusSixConstructionIntersection
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

noncomputable def closedQuadrics {n : ℕ} {ι : Type*} (G : ι → polyGrading k n 2) :
    (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData :=
  ⨆ a, PanelG.RegularCut.equationIdeal (G a)

noncomputable def chartIdeal {n : ℕ} {ι : Type*} (G : ι → polyGrading k n 2) (i : Fin (n+1)) :
    Ideal (MvPolynomial (Fin n) k) := Ideal.span (Set.range fun a => dehomCoeff k i (G a).val)

private theorem chartKernel {n : ℕ} {ι : Type*} (G : ι → polyGrading k n 2) (i : Fin (n+1)) :
    RingHom.ker (chartPresentation (closedQuadrics G).subschemeι i) = chartIdeal G i := by
  let U : (AlgebraicGeometry.Proj (polyGrading k n)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k n) (X i), isAffineOpen_basicOpen_X (R := k) i⟩
  let e := sectionsChartEquiv k i
  have one (a : ι) : (PanelG.RegularCut.equationIdeal (G a)).ideal U =
      Ideal.span {e (dehomCoeff k i (G a).val)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (PanelG.RegularCut.equationIdeal (G a)), Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k (G a) _ (Scheme.IdealSheafData.ker_subschemeι _) i
  have kernel : RingHom.ker ((closedQuadrics G).subschemeι.app U.1).hom =
      (chartIdeal G i).map e.toRingHom := by
    rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
    dsimp only [closedQuadrics, chartIdeal]
    rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.span_range_eq_iSup, Ideal.map_iSup]
    apply iSup_congr
    intro a
    rw [Ideal.map_span, Set.image_singleton]
    exact one a
  change (RingHom.ker ((closedQuadrics G).subschemeι.app U.1).hom).comap e.toRingHom = _
  rw [kernel]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective

noncomputable def chartCoordinateEquiv {n : ℕ} {ι : Type*} (G : ι → polyGrading k n 2) (i : Fin (n+1)) :
    Γ((closedQuadrics G).subscheme, subschemeChart (closedQuadrics G).subschemeι i) ≃+*
      MvPolynomial (Fin n) k ⧸ chartIdeal G i :=
  ((chartPresentation (closedQuadrics G).subschemeι i).quotientKerEquivOfSurjective
    (chartPresentation_surjective _ _)).symm.trans (Ideal.quotEquivOfEq (chartKernel G i))

theorem chartCoordinateEquiv_apply {n : ℕ} {ι : Type*} (G : ι → polyGrading k n 2) (i : Fin (n+1))
    (p : MvPolynomial (Fin n) k) :
    chartCoordinateEquiv G i (chartPresentation (closedQuadrics G).subschemeι i p) =
      Ideal.Quotient.mk (chartIdeal G i) p := by
  rw [chartCoordinateEquiv, RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
    Ideal.quotEquivOfEq_mk]

private theorem dehom_directions (i : Fin 7) (p : MvPolynomial (Fin 7) k) :
    dehomCoeff k i.succ (rename Fin.succ p) = rename Fin.succ (dehomCoeff k i p) := by
  have maps : (dehomCoeff k i.succ).comp (rename (R := k) Fin.succ).toRingHom =
      (rename (R := k) Fin.succ).toRingHom.comp (dehomCoeff k i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [RingHom.comp_apply, dehomCoeff_eq_aeval]
    · intro j
      change dehomCoeff k i.succ (rename Fin.succ (X j)) = rename Fin.succ (dehomCoeff k i (X j))
      rw [rename_X]
      by_cases eqj : j = i
      · subst j
        rw [dehomCoeff_X_self, dehomCoeff_X_self, map_one]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq eqj
        rw [← Fin.succ_succAbove_succ, dehomCoeff_X_succAbove, dehomCoeff_X_succAbove, rename_X]
  exact RingHom.congr_fun maps p

private theorem dehom_vertex (i : Fin 7) :
    dehomCoeff k i.succ (X 0) = X 0 := by
  simpa only [Fin.succ_succAbove_zero] using dehomCoeff_X_succAbove k i.succ 0

noncomputable def fullForms {ι : Type*} (G : ι → polyGrading k 6 2)
    (F : polyGrading k 7 2) : Option ι → polyGrading k 7 2
  | none => F
  | some a => ⟨rename Fin.succ (G a).val, MvPolynomial.IsHomogeneous.rename_isHomogeneous (G a).property⟩

private noncomputable def affineChange (F : polyGrading k 7 2) (i : Fin 7) :
    MvPolynomial (Fin 7) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 6) k) :=
  (finSuccEquiv k 6).trans ((Polynomial.algEquivAevalXAddC
    (-(dehomCoeff k i (Square.translationForm F).val))).restrictScalars k)

private theorem affineChange_directions (F : polyGrading k 7 2) (i : Fin 7) (p : MvPolynomial (Fin 6) k) :
    affineChange F i (rename Fin.succ p) = Polynomial.C p := by
  let e := Polynomial.algEquivAevalXAddC (-(dehomCoeff k i (Square.translationForm F).val))
  change e (finSuccEquiv k 6 (rename Fin.succ p)) = _
  rw [Square.split_directions]
  exact e.commutes p

private theorem affineChange_vertex (F : polyGrading k 7 2) (i : Fin 7) :
    affineChange F i (X 0) = Polynomial.X - Polynomial.C (dehomCoeff k i (Square.translationForm F).val) := by
  let h := dehomCoeff k i (Square.translationForm F).val
  change Polynomial.algEquivAevalXAddC (-h) (finSuccEquiv k 6 (X 0)) = _
  rw [finSuccEquiv_X_zero]
  change Polynomial.aeval (Polynomial.X + Polynomial.C (-h)) Polynomial.X = _
  rw [Polynomial.aeval_X, map_neg, sub_eq_add_neg]

private theorem affineChange_dehom (F : polyGrading k 7 2) (i : Fin 7) (p : MvPolynomial (Fin 8) k) :
    affineChange F i (dehomCoeff k i.succ p) = (Square.changeOfVertex F p).map (dehomCoeff k i) := by
  have along (r : MvPolynomial (Fin 7) k) :
      affineChange F i (dehomCoeff k i.succ (rename Fin.succ r)) =
        (Square.changeOfVertex F (rename Fin.succ r)).map (dehomCoeff k i) := by
    rw [dehom_directions, affineChange_directions, Square.changeOfVertex_directions, Polynomial.map_C]
  have maps : (affineChange F i).toRingEquiv.toRingHom.comp (dehomCoeff k i.succ) =
      (Polynomial.mapRingHom (dehomCoeff k i)).comp (Square.changeOfVertex F).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change affineChange F i (dehomCoeff k i.succ (C c)) =
        (Square.changeOfVertex F (C c)).map (dehomCoeff k i)
      simpa only [rename_C] using along (C c)
    · intro j
      refine Fin.cases ?_ (fun a => ?_) j
      · change affineChange F i (dehomCoeff k i.succ (X 0)) =
          (Square.changeOfVertex F (X 0)).map (dehomCoeff k i)
        rw [dehom_vertex, affineChange_vertex, Square.changeOfVertex_X,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      · change affineChange F i (dehomCoeff k i.succ (X a.succ)) =
          (Square.changeOfVertex F (X a.succ)).map (dehomCoeff k i)
        simpa only [rename_X] using along (X a)
  exact RingHom.congr_fun maps p

variable [CharZero k]

private theorem chartMapIdeal {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) (i : Fin 7) :
    (chartIdeal (fullForms G F) i.succ).map (affineChange F i).toRingEquiv.toRingHom =
      (chartIdeal G i).map Polynomial.C ⊔
        Ideal.span {Polynomial.X ^ 2 - Polynomial.C (dehomCoeff k i (Square.branchForm F).val)} := by
  let e := (affineChange F i).toRingEquiv.toRingHom
  let D := dehomCoeff k i.succ
  let q := dehomCoeff k i (Square.branchForm F).val
  have cpin : dehomCoeff k i (C (Square.vertexScalar F)) = C (Square.vertexScalar F) := by
    simp [dehomCoeff_eq_aeval]
  have fp : e (D F.val) = Polynomial.C (C (Square.vertexScalar F)) * (Polynomial.X ^ 2 - Polynomial.C q) := by
    change affineChange F i (dehomCoeff k i.succ F.val) = _
    rw [affineChange_dehom, Square.changeOfVertex_quadratic F hc, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, cpin]
  have principal : (Ideal.span {D F.val}).map e = Ideal.span {Polynomial.X ^ 2 - Polynomial.C q} := by
    rw [Ideal.map_span, Set.image_singleton, fp]
    apply Ideal.span_singleton_mul_left_unit
    exact ((isUnit_iff_ne_zero.mpr hc).map (C : k →+* MvPolynomial (Fin 6) k)).map Polynomial.C
  have directions (a : ι) : (Ideal.span {D (fullForms G F (some a)).val}).map e =
      (Ideal.span {dehomCoeff k i (G a).val}).map Polynomial.C := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    change Ideal.span {affineChange F i (dehomCoeff k i.succ (rename Fin.succ (G a).val))} = _
    rw [dehom_directions, affineChange_directions]
  calc
    _ = ⨆ a, (Ideal.span {D (fullForms G F a).val}).map e := by
      rw [chartIdeal, Ideal.span_range_eq_iSup, Ideal.map_iSup]
    _ = Ideal.span {Polynomial.X ^ 2 - Polynomial.C q} ⊔ (chartIdeal G i).map Polynomial.C := by
      rw [iSup_option, chartIdeal, Ideal.span_range_eq_iSup, Ideal.map_iSup]
      exact congrArg₂ (· ⊔ ·) principal (iSup_congr directions)
    _ = _ := sup_comm _ _

noncomputable abbrev sectionRing {n : ℕ} {ι : Type*} (G : ι → polyGrading k n 2) (i : Fin (n+1)) :=
  Γ((closedQuadrics G).subscheme, subschemeChart (closedQuadrics G).subschemeι i)

/-- The functions on a standard direction chart of the complete intersection are the
monic quadratic algebra over the corresponding direction-chart polynomial quotient. -/
noncomputable def chartRoot {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) (i : Fin 7) :
    sectionRing (fullForms G F) i.succ ≃+*
      AdjoinRoot (Square.directionEquation (chartIdeal G i) (dehomCoeff k i (Square.branchForm F).val)) :=
  (chartCoordinateEquiv (fullForms G F) i.succ).trans
    ((Ideal.quotientEquiv _ _ (affineChange F i).toRingEquiv (chartMapIdeal G F hc i).symm).trans
      (Square.algebraOverDirections (chartIdeal G i) (dehomCoeff k i (Square.branchForm F).val)).toRingEquiv)

private theorem chartRoot_apply {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) (i : Fin 7) (p : MvPolynomial (Fin 7) k) :
    chartRoot G F hc i (chartPresentation (closedQuadrics (fullForms G F)).subschemeι i.succ p) =
      Square.algebraOverDirections (chartIdeal G i) (dehomCoeff k i (Square.branchForm F).val)
        (Ideal.Quotient.mk _ (affineChange F i p)) := by
  simp only [chartRoot, RingEquiv.trans_apply, chartCoordinateEquiv_apply, Ideal.quotientEquiv_mk] <;> rfl

/-- The actual sheaf section represented by (X₀ + h)/Xᵢ is sent to the quadratic root. -/
theorem chartRoot_translated_vertex {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) (i : Fin 7) :
    chartRoot G F hc i (chartPresentation (closedQuadrics (fullForms G F)).subschemeι i.succ
      (dehomCoeff k i.succ (X 0 + rename Fin.succ (Square.translationForm F).val))) = AdjoinRoot.root _ := by
  rw [chartRoot_apply, map_add (dehomCoeff k i.succ), dehom_vertex, dehom_directions, map_add (affineChange F i),
    affineChange_vertex, affineChange_directions, sub_add_cancel, Square.algebraOverDirections_variable]

/-- The base map on the two actual affine section rings. -/
noncomputable def baseChartMap {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) (i : Fin 7) :
    sectionRing G i →+* sectionRing (fullForms G F) i.succ :=
  (chartRoot G F hc i).symm.toRingHom.comp ((AdjoinRoot.of _).comp (chartCoordinateEquiv G i).toRingHom)

private theorem inverseComposite_value {A B C D : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (e : A ≃+* B) (j : C →+* B) (f : D ≃+* C)
    (x : D) (y : A) (z : C) (hx : f x = z) (hy : e y = j z) :
    (e.symm.toRingHom.comp (j.comp f.toRingHom)) x = y :=
  e.symm_apply_eq.mpr ((congrArg j hx).trans hy.symm)

private theorem chartRoot_direction {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) (i : Fin 7) (p : MvPolynomial (Fin 7) k) :
    chartRoot G F hc i (chartPresentation (closedQuadrics (fullForms G F)).subschemeι i.succ
      (dehomCoeff k i.succ (rename Fin.succ p))) =
      AdjoinRoot.of (Square.directionEquation (chartIdeal G i) (dehomCoeff k i (Square.branchForm F).val))
        (Ideal.Quotient.mk (chartIdeal G i) (dehomCoeff k i p)) := by
  let r := dehomCoeff k i p
  let J := chartIdeal G i
  let q := dehomCoeff k i (Square.branchForm F).val
  let K : Ideal (Polynomial (MvPolynomial (Fin 6) k)) := J.map Polynomial.C ⊔ Ideal.span {Polynomial.X ^ 2 - Polynomial.C q}
  have polynomial : affineChange F i (dehomCoeff k i.succ (rename Fin.succ p)) = Polynomial.C r :=
    (congrArg (affineChange F i) (dehom_directions i p)).trans (affineChange_directions F i r)
  have quotient := congrArg (Ideal.Quotient.mk K) polynomial
  exact (chartRoot_apply G F hc i (dehomCoeff k i.succ (rename Fin.succ p))).trans
    ((congrArg (Square.algebraOverDirections J q) quotient).trans (Square.algebraOverDirections_base J q r))

/-- Pullback preserves every dehomogenized direction polynomial, in particular
the coordinate ratios Xⱼ/Xᵢ and the constants of the original field. -/
theorem baseChartMap_directions {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)
    (hc : Square.vertexScalar F ≠ 0) (i : Fin 7) (p : MvPolynomial (Fin 7) k) :
    baseChartMap G F hc i (chartPresentation (closedQuadrics G).subschemeι i (dehomCoeff k i p)) =
      chartPresentation (closedQuadrics (fullForms G F)).subschemeι i.succ
        (dehomCoeff k i.succ (rename Fin.succ p)) := by
  let J := chartIdeal G i
  let q := dehomCoeff k i (Square.branchForm F).val
  let x : sectionRing G i := chartPresentation (closedQuadrics G).subschemeι i (dehomCoeff k i p)
  let y : sectionRing (fullForms G F) i.succ := chartPresentation (closedQuadrics (fullForms G F)).subschemeι i.succ
    (dehomCoeff k i.succ (rename Fin.succ p))
  let z : MvPolynomial (Fin 6) k ⧸ J := Ideal.Quotient.mk J (dehomCoeff k i p)
  unfold baseChartMap
  exact inverseComposite_value (chartRoot G F hc i) (AdjoinRoot.of (Square.directionEquation J q))
    (chartCoordinateEquiv G i) x y z (chartCoordinateEquiv_apply G i (dehomCoeff k i p))
    (chartRoot_direction G F hc i p)

noncomputable abbrev pluckerForms (b : Fin 10 → One k 6) (a : Fin 5) : polyGrading k 6 2 :=
  restrictForm b (PanelB.pluckerQuadrics k a)

theorem pluckerSliceIdeal (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤) :
    (PanelB.pluckerIdeal k).comap (embedding b hb) = closedQuadrics (pluckerForms b) :=
  (pfaffianIdeal_comap b hb).trans (by rfl)

/-- The marked coordinates of the original relative quadric identify the literal
scheme-theoretic intersection on P⁷, with the same five equations used on the base. -/
theorem suppliedSectionIdeal (L : Fin 3 → One k 10) (Q : QuadraticSection L)
    (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
    (e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ (linearIdeal L).subscheme)
    (triangle : e.hom ≫ (linearIdeal L).subschemeι = embedding (Coordinates.extendRows b)
      (Coordinates.extendRows_span b hb))
    (F : polyGrading k 7 2) (cut : (quadricIdeal L Q).comap e.hom = PanelG.RegularCut.equationIdeal F) :
    (sectionIdeal L Q).comap (e.hom ≫ (linearIdeal L).subschemeι) = closedQuadrics (fullForms (pluckerForms b) F) := by
  let I := linearIdeal L
  let Z := quadricIdeal L Q
  let m := e.hom ≫ I.subschemeι
  let g := Coordinates.extendRows b
  let s := Coordinates.extendRows_span b hb
  let rows := fullForms (pluckerForms b) F
  have cone : (coneIdeal k).comap m = ⨆ t : Fin 5, PanelG.RegularCut.equationIdeal (rows (some t)) := by
    calc
      _ = (coneIdeal k).comap (embedding g s) := congrArg (fun j => (coneIdeal k).comap j) triangle
      _ = _ := by
        change (⨆ t : Fin 5, PanelG.RegularCut.equationIdeal (coneQuadric k t)).comap (embedding g s) = _
        rw [(Scheme.IdealSheafData.map_gc (embedding g s)).l_iSup]
        apply iSup_congr
        intro t
        have form : restrictForm g (coneQuadric k t) = rows (some t) :=
          Subtype.ext (Coordinates.extendRows_directions b (PanelB.pluckerQuadrics k t).val)
        exact (equation_comap g s (coneQuadric k t)).trans
          (congrArg (fun H : polyGrading k 7 2 => PanelG.RegularCut.equationIdeal H) form)
  have own : (Z.subschemeι ≫ I.subschemeι).ker.comap I.subschemeι = Z :=
    (AlgebraicGeometry.ker_comap_of_factorization (Z.subschemeι ≫ I.subschemeι)
      I.subschemeι Z.subschemeι rfl).trans Z.ker_subschemeι
  have equation : (Z.subschemeι ≫ I.subschemeι).ker.comap m = PanelG.RegularCut.equationIdeal F :=
    (Scheme.IdealSheafData.comap_comp _ e.hom I.subschemeι).trans
      ((congrArg (fun H : I.subscheme.IdealSheafData => H.comap e.hom) own).trans cut)
  change (coneIdeal k ⊔ (Z.subschemeι ≫ I.subschemeι).ker).comap m = _
  rw [Scheme.IdealSheafData.comap_sup, cone, equation, closedQuadrics, iSup_option]
  exact sup_comm _ _

end FanoThreefolds.PanelE.GenusSix.DirectionChart
