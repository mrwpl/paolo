import DelPezzo.ContractionProposal
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.IsomorphismInvariance
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
import MMP.AlgebraicGeometry.Intersection.Surface.Symmetry

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

section Pairing

variable {k : Type u} [Field k] {X : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) [IsProper sX] (hd : topologicalKrullDim X ≤ 2)

theorem invertible_pair (L M : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    ∀ j : Fin 2, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (![L, M] j) := by
  intro j
  fin_cases j
  exacts [hL, hM]

/-- Two-factor intersection, using the actual native Euler-intersection API. -/
noncomputable def surfacePair (L M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] : ℤ :=
  letI := invertible_pair L M
  AlgebraicGeometry.intersectionNumber k sX (𝟙 X) 2 hd ![L, M]

theorem surfacePair_comm (L M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    surfacePair sX hd L M = surfacePair sX hd M L := by
  letI := invertible_pair L M
  letI := invertible_pair M L
  unfold surfacePair
  rw [← AlgebraicGeometry.intersectionNumber_comp_perm k sX (𝟙 X) 2 hd ![M, L]
    (Equiv.swap 0 1)]
  exact AlgebraicGeometry.intersectionNumber_congr_family k sX (𝟙 X) 2 hd
    (funext fun j => by fin_cases j <;> rfl)

theorem surfacePair_congr_left {L L' : X.Modules} (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L']
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (e : L ≅ L') :
    surfacePair sX hd L M = surfacePair sX hd L' M := by
  letI := invertible_pair L M
  letI := invertible_pair L' M
  unfold surfacePair
  exact AlgebraicGeometry.intersectionNumber_eq_of_iso_at k sX (𝟙 X) 2 hd _ _ 0
    (fun j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl) e

theorem mori_selfIntersection_eq_surfacePair (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    MMP.Mori.sheafSelfIntersectionNumber k sX (𝟙 X) 2 hd L = surfacePair sX hd L L := by
  letI := invertible_pair L L
  rw [MMP.Mori.sheafSelfIntersectionNumber,
    MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber]
  unfold surfacePair
  exact AlgebraicGeometry.intersectionNumber_congr_family k sX (𝟙 X) 2 hd
    (funext fun j => by fin_cases j <;> rfl)

theorem canonicalSquareIs_iff
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (canonicalBundle sX)] (n : ℤ) :
    CanonicalSquareIs sX n ↔ surfacePair sX hd (canonicalBundle sX) (canonicalBundle sX) = n := by
  constructor
  · rintro ⟨_, hd', _, hn⟩
    rw [mori_selfIntersection_eq_surfacePair] at hn
    exact hn
  · intro hn
    refine ⟨inferInstance, hd, inferInstance, ?_⟩
    rw [mori_selfIntersection_eq_surfacePair]
    exact hn

end Pairing

section TopProjection

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
variable [IsProper sX] [IsProper sY] [IsIntegral X] [IsIntegral Y]

/-- A degree-one proper dominant map preserves top intersections. This uses
the already compiled Stacks 0BET theorem, with no finiteness assumption. -/
theorem topIntersection_pullback_degree_one
    (π : X ⟶ Y) [IsProper π] [IsDominant π] (hcomm : π ≫ sY = sX)
    (hdX : topologicalKrullDim X = 2) (hdY : topologicalKrullDim Y = 2)
    (hdegree : AlgebraicGeometry.degreeOver π = 1) (L : Fin 2 → Y.Modules)
    [∀ j, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L j)] :
    AlgebraicGeometry.intersectionNumber k sX (𝟙 X) 2 hdX.le
        (fun j => (Scheme.Modules.pullback π).obj (L j)) =
      AlgebraicGeometry.intersectionNumber k sY (𝟙 Y) 2 hdY.le L := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  letI : Surjective π :=
    surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range
  letI : Surjective (𝟙 X ≫ π) := by simpa using (inferInstance : Surjective π)
  letI : Surjective (𝟙 X ≫ π).imageι := surjective_imageι (𝟙 X ≫ π)
  letI : IsIso (𝟙 X ≫ π).imageι :=
    isIso_of_isClosedImmersion_of_surjective (𝟙 X ≫ π).imageι
  letI : IsIntegral (𝟙 X ≫ π).image := Stacks.Chow.isIntegral_image (𝟙 X ≫ π)
  letI : IsProper (𝟙 X ≫ π).toImage := Stacks.Chow.isProper_toImage (𝟙 X ≫ π)
  have hIm : topologicalKrullDim (𝟙 X ≫ π).image = 2 :=
    (IsHomeomorph.topologicalKrullDim_eq (𝟙 X ≫ π).imageι
      (isHomeomorph_iff_isEmbedding_surjective.mpr
        ⟨(𝟙 X ≫ π).imageι.isEmbedding, (𝟙 X ≫ π).imageι.surjective⟩)).trans hdY
  have hpull := AlgebraicGeometry.intersectionNumber_pullback_eq_degreeOver_mul
    k sX sY π hcomm (𝟙 X) 2 hdX L hIm
  have hdeg : AlgebraicGeometry.degreeOver (𝟙 X ≫ π).toImage = 1 := by
    rw [← AlgebraicGeometry.degreeOver_eq_degreeOver_of_isIso π (𝟙 X ≫ π).toImage
      (𝟙 X ≫ π).imageι ((𝟙 X ≫ π).toImage_imageι.trans (Category.id_comp π)), hdegree]
  rw [hdeg, Nat.cast_one, one_mul] at hpull
  exact hpull.trans (AlgebraicGeometry.intersectionNumber_eq_intersectionNumber_id
    k sY (𝟙 X ≫ π).imageι 2 hIm.le hdY.le L)

end TopProjection

end DelPezzo
