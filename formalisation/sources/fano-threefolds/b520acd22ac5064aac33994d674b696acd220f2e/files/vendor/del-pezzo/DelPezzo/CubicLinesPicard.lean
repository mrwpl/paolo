import DelPezzo.CubicLinesPicardPoint
import DelPezzo.ClassificationPlane
import DelPezzo.ClassificationQuadric
import DelPezzo.BlowupCriterionPlanePairing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ResolutionOfSurfaces (pointBlowUpToBase)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace DelPezzo.CubicPicard

private def emptyCoordinates : (ℤ × (Fin 0 → ℤ)) ≃+ ℤ where
  toFun := Prod.fst
  invFun d := (d, 0)
  left_inv v := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Put the last blowup at coordinate zero and retain the old coordinates in the tail. -/
private def pointCoordinates (n : ℕ) :
    (ℤ × (Fin (n + 1) → ℤ)) ≃+ (ℤ × (Fin n → ℤ)) × ℤ where
  toFun v := ((v.1, fun i => v.2 i.succ), v.2 0)
  invFun v := (v.1.1, Fin.cons (α := fun _ : Fin (n + 1) => ℤ) v.2 v.1.2)
  left_inv v := Prod.ext rfl (Fin.cons_self_tail (α := fun _ : Fin (n + 1) => ℤ) v.2)
  right_inv v := Prod.ext (Prod.ext rfl (Fin.tail_cons (α := fun _ : Fin (n + 1) => ℤ) v.2 v.1.2))
    (Fin.cons_zero (α := fun _ : Fin (n + 1) => ℤ) v.2 v.1.2)
  map_add' _ _ := rfl

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Adding a point blowup appends one orthogonal exceptional basis vector of square minus one. -/
theorem coordinates_point {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    (hY : IsSmoothProjectiveIntegralSurface s) (p : Y) (hp : IsClosed ({p} : Set Y))
    {n : ℕ} (h : HasCoordinates s hY n) :
    HasCoordinates (pointBlowUpToBase hp ≫ s) (smoothProjectiveIntegralSurface_pointBlowUp s hY p hp)
      (n + 1) := by
  obtain ⟨a, oldPair, oldCan⟩ := h
  obtain ⟨e, pair, can⟩ := point_decomposition s hY p hp
  let t := ((pointCoordinates n).trans (a.prodCongr (AddEquiv.refl ℤ))).trans e
  let r := pointBlowUpToBase hp ≫ s
  let hb := smoothProjectiveIntegralSurface_pointBlowUp s hY p hp
  have value (v : ℤ × (Fin (n + 1) → ℤ)) :
      t v = e (a (v.1, fun i => v.2 i.succ), v.2 0) := rfl
  refine ⟨t, fun v w => ?_, ?_⟩
  · let v' : ℤ × (Fin n → ℤ) := (v.1, fun i => v.2 i.succ)
    let w' : ℤ × (Fin n → ℤ) := (w.1, fun i => w.2 i.succ)
    rw [value v, value w]
    calc
      form r hb (e (a v', v.2 0)) (e (a w', w.2 0)) =
          form s hY (a v') (a w') - v.2 0 * w.2 0 := pair (a v', v.2 0) (a w', w.2 0)
      _ = v.1 * w.1 - (∑ i : Fin n, v.2 i.succ * w.2 i.succ) - v.2 0 * w.2 0 :=
        congrArg (· - v.2 0 * w.2 0) (oldPair v' w')
      _ = _ := by rw [Fin.sum_univ_succ (fun i : Fin (n + 1) => v.2 i * w.2 i)]; ring
  · rw [value]
    change e (a (-3, fun _ => -1), -1) = _
    rwa [oldCan]

variable (k) [CharZero k]

/-- Picard coordinates on the actual polynomial plane. Its canonical class is the twist by −3. -/
theorem coordinates_plane : HasCoordinates (projToSpecCoeff k 2)
    (polynomialPlane_isSmoothProjectiveIntegralSurface k) 0 := by
  let p := projToSpecCoeff k 2
  let hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  letI : IsProjectiveVariety k p := hP.1
  let e := Stacks.PicardUFD.twistPicardAddEquiv k 2 (by decide)
  refine ⟨emptyCoordinates.trans e, fun v w => ?_, ?_⟩
  · change surfacePicardForm p hP.2.2.le (Stacks.PicardUFD.twistPicardHom k 2 v.1)
      (Stacks.PicardUFD.twistPicardHom k 2 w.1) = _
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using
      (planeTwistPicardForm k hP.2.2.le v.1 w.1)
  · change Stacks.PicardUFD.twistPicardHom k 2 (-3) = canonical p hP
    rw [Stacks.PicardUFD.twistPicardHom_apply]
    exact (Scheme.picardClass_eq_iff _ _ _ _ _).2 ⟨(BlowupCriterion.planeCanonicalIsoTwist k).symm⟩

/-- Iterate the point decomposition along the actual finite reduced plane centre.
The chosen ordering of the exceptional classes need not be specified in advance. -/
theorem coordinates_plane_finite (S : Finset (AlgebraicGeometry.Proj (polyGrading k 2))) :
    ∀ (hc : IsClosed (S : Set (AlgebraicGeometry.Proj (polyGrading k 2))))
      (hp : ∀ p ∈ S, IsClosed ({p} : Set (AlgebraicGeometry.Proj (polyGrading k 2)))),
      HasCoordinates (blowUpToBase (OrdinaryCentres.finiteIdeal S hc) ≫ projToSpecCoeff k 2)
        (OrdinaryCentres.finiteBlowup_isSurface _ (polynomialPlane_isSmoothProjectiveIntegralSurface k) S hc hp)
        S.card := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let s := projToSpecCoeff k 2
  let hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  refine Finset.strongInductionOn (p := fun T : Finset P =>
    ∀ (hc : IsClosed (T : Set P)) (hp : ∀ p ∈ T, IsClosed ({p} : Set P)),
      HasCoordinates (blowUpToBase (OrdinaryCentres.finiteIdeal T hc) ≫ s)
        (OrdinaryCentres.finiteBlowup_isSurface s hP T hc hp) T.card) S ?_
  intro T ih hc hp
  have hT := OrdinaryCentres.finiteBlowup_isSurface s hP T hc hp
  by_cases ht : T = ∅
  · subst T
    let b := blowUpToBase (OrdinaryCentres.finiteIdeal (∅ : Finset P) hc)
    haveI : IsIso b := isIso_blowUpToBase_of_support_eq_empty _
      ((Scheme.IdealSheafData.coe_support_vanishingIdeal _).trans Finset.coe_empty)
    exact coordinates_of_iso (b ≫ s) s hT hP (asIso b) rfl (coordinates_plane k)
  · obtain ⟨p, hpt⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    obtain ⟨hd, w, hw, _, _, e, he⟩ := OrdinaryCentres.remove_point T hc hp p hpt
    let b := blowUpToBase (OrdinaryCentres.finiteIdeal (T.erase p) hd)
    have hp' := fun q (hq : q ∈ T.erase p) => hp q (Finset.mem_of_mem_erase hq)
    have hb := OrdinaryCentres.finiteBlowup_isSurface s hP _ hd hp'
    have prior := ih (T.erase p) (Finset.erase_ssubset hpt) hd hp'
    have nextCoords := coordinates_point (b ≫ s) hb w hw prior
    have hW := smoothProjectiveIntegralSurface_pointBlowUp (b ≫ s) hb w hw
    have overBase : e.hom ≫ pointBlowUpToBase hw ≫ b = blowUpToBase (OrdinaryCentres.finiteIdeal T hc) := he
    have overk : e.hom ≫ pointBlowUpToBase hw ≫ b ≫ s = blowUpToBase (OrdinaryCentres.finiteIdeal T hc) ≫ s :=
      (congrArg (e.hom ≫ ·) (Category.assoc (pointBlowUpToBase hw) b s).symm).trans
        ((Category.assoc e.hom (pointBlowUpToBase hw ≫ b) s).symm.trans (congrArg (· ≫ s) overBase))
    have htower := coordinates_of_iso _ _ hT hW e overk nextCoords
    rwa [Finset.card_erase_add_one hpt] at htower

end DelPezzo.CubicPicard

namespace DelPezzo

/-- A degree-three del Pezzo surface has the actual Picard lattice of its six-point
plane presentation. The coordinates denote dH − ∑ mᵢEᵢ. -/
theorem cubicLines_picardCoordinates {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (hX : IsSmoothProjectiveIntegralSurface s)
    (ha : IntrinsicAnticanonicalAmple s) (h3 : CanonicalSquareIs s 3) :
    letI : IsProjectiveVariety k s := hX.1
    letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
    letI : Smooth s := hX.2.1
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
    letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
    let sm := (MMP.Mori.isSmoothScheme_iff s).2 hX.2.1
    ∃ e : (ℤ × (Fin 6 → ℤ)) ≃+ Stacks.Picard.ofScheme X,
      (∀ v w, surfacePicardForm s hX.2.2.le (e v) (e w) = v.1 * w.1 - ∑ i, v.2 i * w.2 i) ∧
      (∀ v, surfacePicardForm s hX.2.2.le (surfaceCanonicalClass s sm hX.2.2) (e v) =
        -3 * v.1 + ∑ i, v.2 i) := by
  classical
  letI : IsProjectiveVariety k s := hX.1
  letI : MMP.Mori.IsVariety k s := hX.1.toIsVariety
  letI : Smooth s := hX.2.1
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field s)
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have hn : ¬ IsSplitQuadricOver s := by
    intro h
    have := canonicalSquareIs_unique s h3 (classification_of_split_quadric s hX h).2
    omega
  obtain ⟨S, hS⟩ := classification_plane_model_of_not_split s hX ha hn
  have hsix : S.card = 6 := by
    have := canonicalSquareIs_unique s h3 (classification_of_plane_model s hX S hS).2
    omega
  obtain ⟨_, _, hp, a, overk⟩ := hS
  let hc := OrdinaryCentres.closed_finset S hp
  let b := blowUpToBase (OrdinaryCentres.finiteIdeal S hc) ≫ projToSpecCoeff k 2
  let hb := OrdinaryCentres.finiteBlowup_isSurface _ (polynomialPlane_isSmoothProjectiveIntegralSurface k) S hc hp
  have coords := CubicPicard.coordinates_of_iso s b hX hb a overk (CubicPicard.coordinates_plane_finite k S hc hp)
  rw [hsix] at coords
  obtain ⟨e, pair, can⟩ := coords
  refine ⟨e, pair, fun v => ?_⟩
  change CubicPicard.form s hX (CubicPicard.canonical s hX) (e v) = _
  rw [← can, pair]
  simp only [neg_one_mul, Finset.sum_neg_distrib, sub_neg_eq_add]

end DelPezzo
