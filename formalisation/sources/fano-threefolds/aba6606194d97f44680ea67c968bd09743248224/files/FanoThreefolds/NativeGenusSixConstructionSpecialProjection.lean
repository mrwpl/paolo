import FanoThreefolds.NativeGenusSixConstructionSpecialOverlap
import FanoThreefolds.NativeGenusSixConstructionSpecialCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection FanoThreefolds.PanelE.PointProjAtlas

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

/-- A square of restriction homomorphisms gives the corresponding restriction of affine scheme maps. -/
private theorem affineMap_restrict {X Y : Scheme.{u}} {U W : X.Opens} {V T : Y.Opens}
    (hX : W ≤ U) (hY : T ≤ V) (hv : IsAffineOpen V) (ht : IsAffineOpen T)
    (f : Γ(Y,V) →+* Γ(X,U)) (w : Γ(Y,T) →+* Γ(X,W))
    (square : w.comp (Y.presheaf.map (homOfLE hY).op).hom =
      (X.presheaf.map (homOfLE hX).op).hom.comp f) :
    X.homOfLE hX ≫ U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) ≫ hv.fromSpec =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom w) ≫ ht.fromSpec := by
  have catSquare : CommRingCat.ofHom f ≫ X.presheaf.map (homOfLE hX).op =
        Y.presheaf.map (homOfLE hY).op ≫ CommRingCat.ofHom w :=
    congrArg (fun a : Γ(Y,V) →+* Γ(X,W) => CommRingCat.ofHom a) square.symm
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc W U hX, ← Spec.map_comp_assoc,
    catSquare, Spec.map_comp_assoc, hv.map_fromSpec ht (homOfLE hY).op]

variable {k : Type u} [Field k] [CharZero k] {ι : Type*}
variable (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2) (hc : Square.vertexScalar F ≠ 0)

noncomputable abbrev sheetChart (a : Fin 7) := subschemeChart (sheetIncl G F) a.succ
noncomputable abbrev dirChart (a : Fin 7) := subschemeChart (dirIncl G) a

/-- Projection away from the cone vertex on a single actual direction chart. -/
noncomputable def chartProjection (a : Fin 7) :
    (sheetChart G F a).toScheme ⟶ (closedQuadrics G).subscheme :=
  (sheetChart G F a).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (baseChartMap G F hc a)) ≫
    (isAffineOpen_subschemeChart (dirIncl G) a).fromSpec

private theorem projection_agrees (a b : Fin 7) :
    (closedQuadrics (fullForms G F)).subscheme.homOfLE
          (inf_le_left : sheetChart G F a ⊓ sheetChart G F b ≤ _) ≫ chartProjection G F hc a =
      (closedQuadrics (fullForms G F)).subscheme.homOfLE inf_le_right ≫ chartProjection G F hc b := by
  let T := dirChart G a ⊓ dirChart G b
  have ht : IsAffineOpen T := by
    change IsAffineOpen (subschemeChart (dirIncl G) a ⊓ subschemeChart (dirIncl G) b)
    rw [overlap_eq_basicOpen (dirIncl G) a b]
    exact (isAffineOpen_subschemeChart (dirIncl G) a).basicOpen _
  obtain ⟨w, left, right⟩ := exists_overlapMap G F hc a b
  have l := affineMap_restrict (inf_le_left : sheetChart G F a ⊓ sheetChart G F b ≤ _)
    (inf_le_left : T ≤ _) (isAffineOpen_subschemeChart (dirIncl G) a) ht
    (baseChartMap G F hc a) w left
  have r := affineMap_restrict (inf_le_right : sheetChart G F a ⊓ sheetChart G F b ≤ _)
    (inf_le_right : T ≤ _) (isAffineOpen_subschemeChart (dirIncl G) b) ht
    (baseChartMap G F hc b) w right
  exact l.trans r.symm

/-- Projection from the marked vertex is a morphism to the actual closed Plücker slice. -/
theorem exists_specialProjection :
    ∃ π : (closedQuadrics (fullForms G F)).subscheme ⟶ (closedQuadrics G).subscheme,
      ∀ a : Fin 7, (sheetChart G F a).ι ≫ π = chartProjection G F hc a := by
  let Z := (closedQuadrics (fullForms G F)).subscheme
  let U := sheetChart G F
  let cover := Z.openCoverOfIsOpenCover U (specialDirectionCover G F hc)
  let M := chartProjection G F hc
  have compat (a b : Fin 7) :
      pullback.fst (U a).ι (U b).ι ≫ M a = pullback.snd _ _ ≫ M b := by
    apply (cancel_epi (isPullback_opens_inf (U a) (U b)).isoPullback.hom).mp
    simpa only [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc] using
      (show Z.homOfLE (inf_le_left : U a ⊓ U b ≤ _) ≫ M a = Z.homOfLE inf_le_right ≫ M b
        from projection_agrees G F hc a b)
  exact ⟨cover.glueMorphisms M compat, fun a => cover.ι_glueMorphisms M compat a⟩

noncomputable def specialProjection :
    (closedQuadrics (fullForms G F)).subscheme ⟶ (closedQuadrics G).subscheme :=
  (exists_specialProjection G F hc).choose

theorem specialProjection_chart (a : Fin 7) :
    (sheetChart G F a).ι ≫ specialProjection G F hc = chartProjection G F hc a :=
  (exists_specialProjection G F hc).choose_spec a

end FanoThreefolds.PanelE.GenusSix.DirectionChart
