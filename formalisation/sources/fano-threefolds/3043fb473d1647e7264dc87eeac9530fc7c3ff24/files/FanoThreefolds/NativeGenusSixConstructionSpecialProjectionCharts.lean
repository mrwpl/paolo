import FanoThreefolds.NativeGenusSixConstructionSpecialProjection

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

private theorem fromSpec_other {Y : Scheme.{u}} {U V : Y.Opens} (hu : IsAffineOpen U)
    (r : Γ(Y,U)) (overlap : U ⊓ V = Y.basicOpen r) :
    hu.fromSpec ⁻¹ᵁ V = PrimeSpectrum.basicOpen r := by
  have restrict : hu.fromSpec ⁻¹ᵁ V = hu.fromSpec ⁻¹ᵁ (U ⊓ V) := by
    change hu.fromSpec ⁻¹ᵁ V = (hu.fromSpec ⁻¹ᵁ U) ⊓ (hu.fromSpec ⁻¹ᵁ V)
    rw [hu.fromSpec_preimage_self, top_inf_eq]
  rw [overlap] at restrict
  exact restrict.trans (hu.fromSpec_preimage_basicOpen r)

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
variable (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

private theorem chartProjection_preimage (a b : Fin 7) :
    chartProjection G F hc a ⁻¹ᵁ dirChart G b = (sheetChart G F a).ι ⁻¹ᵁ sheetChart G F b := by
  let U := sheetChart G F a
  let hV := isAffineOpen_subschemeChart (dirIncl G) a
  let φ := baseChartMap G F hc a
  let r := coordRatio (dirIncl G) a b
  let r' := coordRatio (sheetIncl G F) a.succ b.succ
  have target : hV.fromSpec ⁻¹ᵁ dirChart G b = PrimeSpectrum.basicOpen r :=
    fromSpec_other hV r (overlap_eq_basicOpen (dirIncl G) a b)
  have source : (sheetChart G F a).ι ⁻¹ᵁ ((closedQuadrics (fullForms G F)).subscheme.basicOpen r') =
      U.ι ⁻¹ᵁ sheetChart G F b := by
    rw [← overlap_eq_basicOpen (sheetIncl G F) a.succ b.succ]
    change (U.ι ⁻¹ᵁ U) ⊓ (U.ι ⁻¹ᵁ sheetChart G F b) = _
    rw [U.ι_preimage_self, top_inf_eq]
  change U.toSpecΓ ⁻¹ᵁ ((Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ (hV.fromSpec ⁻¹ᵁ dirChart G b)) = _
  rw [target]
  change U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (φ r) = _
  exact (congrArg (fun t : sectionRing (fullForms G F) a.succ =>
    U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen t) (baseChartMap_ratio G F hc a b)).trans
      ((Scheme.Opens.toSpecΓ_preimage_basicOpen U r').trans source)

/-- Every target standard open has exactly its corresponding source direction chart as preimage. -/
theorem specialProjection_preimage (b : Fin 7) :
    specialProjection G F hc ⁻¹ᵁ dirChart G b = sheetChart G F b := by
  ext x
  obtain ⟨a, hxa⟩ := (specialDirectionCover G F hc).exists_mem x
  let z : sheetChart G F a := ⟨x, hxa⟩
  have point : specialProjection G F hc x = chartProjection G F hc a z :=
    congrArg (fun f : (sheetChart G F a).toScheme ⟶ (closedQuadrics G).subscheme => f z)
      (specialProjection_chart G F hc a)
  change specialProjection G F hc x ∈ dirChart G b ↔ x ∈ sheetChart G F b
  rw [point]
  exact SetLike.ext_iff.mp (chartProjection_preimage G F hc a b) z

omit [CharZero k] in
private theorem affineMap_over {X Y : Scheme.{u}} {s : X ⟶ Spec (.of k)} {t : Y ⟶ Spec (.of k)}
    {U : X.Opens} {V : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (f : Γ(Y,V) →+* Γ(X,U)) (h : t.appLE ⊤ V le_top ≫ CommRingCat.ofHom f = s.appLE ⊤ U le_top) :
    U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) ≫ hv.fromSpec ≫ t = U.ι ≫ s := by
  let htop := isAffineOpen_top (Spec (.of k))
  have target := IsAffineOpen.SpecMap_appLE_fromSpec t htop hv le_top
  have source := IsAffineOpen.SpecMap_appLE_fromSpec s htop hu le_top
  rw [← target, ← Spec.map_comp_assoc, h, source, hu.toSpecΓ_fromSpec_assoc]

/-- The global projection commutes with the original projective structure morphisms over k. -/
theorem specialProjection_over :
    specialProjection G F hc ≫ dirIncl G ≫ projToSpecCoeff k 6 = sheetIncl G F ≫ projToSpecCoeff k 7 := by
  let Z := (closedQuadrics (fullForms G F)).subscheme
  let j := dirIncl G
  let i := sheetIncl G F
  let t := j ≫ projToSpecCoeff k 6
  let s := i ≫ projToSpecCoeff k 7
  let cover := Z.openCoverOfIsOpenCover (sheetChart G F) (specialDirectionCover G F hc)
  apply cover.hom_ext
  intro a
  let U := sheetChart G F a
  let V := dirChart G a
  let f := baseChartMap G F hc a
  have h : t.appLE ⊤ V le_top ≫ CommRingCat.ofHom f = s.appLE ⊤ U le_top := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    obtain ⟨r,rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).surjective c
    exact ((congrArg f (chartPresentation_C j a r).symm).trans (baseChartMap_constant G F hc a r)).trans
      (chartPresentation_C i a.succ r)
  change (sheetChart G F a).ι ≫ specialProjection G F hc ≫ t = U.ι ≫ s
  rw [← Category.assoc, specialProjection_chart G F hc a]
  simp only [chartProjection, Category.assoc]
  exact affineMap_over (s := s) (t := t) (U := sheetChart G F a) (V := dirChart G a)
    (isAffineOpen_subschemeChart (sheetIncl G F) a.succ)
    (isAffineOpen_subschemeChart (dirIncl G) a) (baseChartMap G F hc a) h

end FanoThreefolds.PanelE.GenusSix.DirectionChart
