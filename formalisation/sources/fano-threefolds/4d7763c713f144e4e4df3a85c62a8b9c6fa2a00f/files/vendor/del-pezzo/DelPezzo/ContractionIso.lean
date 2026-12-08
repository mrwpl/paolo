import DelPezzo.ContractionCanonical
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleBaseChange
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- The canonical bundle pulls back under an isomorphism over the given field. -/
noncomputable def canonicalBundle_isoPullback
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    (e : X ≅ Y) (hc : e.hom ≫ sY = sX) :
    (Scheme.Modules.pullback e.hom).obj (canonicalBundle sY) ≅ canonicalBundle sX := by
  have hc' : e.hom ≫ sY = sX ≫ 𝟙 (Spec (.of k)) := by simpa using hc
  have hforms : IsIso (Scheme.Hom.relativeDifferentialFormsMap e.hom sY sX (𝟙 _) hc' 2) :=
    Scheme.Hom.isIso_relativeDifferentialFormsMap_of_etale e.hom sY sX (𝟙 _) hc' 2
  exact @asIso _ _ _ _ (Scheme.Hom.relativeDifferentialFormsMap e.hom sY sX (𝟙 _) hc' 2) hforms

noncomputable def anticanonicalBundle_isoPullback
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (canonicalBundle sY)]
    (e : X ≅ Y) (hc : e.hom ≫ sY = sX) :
    (Scheme.Modules.pullback e.hom).obj (anticanonicalBundle sY) ≅ anticanonicalBundle sX := by
  letI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (canonicalBundle sY) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry
      Y.presheaf Y.ringCatSheaf.2 _).2 inferInstance
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank (canonicalBundle sY) 1 :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one Y _).1 inferInstance
  have hdual : IsIso (Stacks.Chow.pullbackDualMap e.hom (canonicalBundle sY)) :=
    Stacks.Chow.pullbackDualMap_isIso e.hom (canonicalBundle sY)
      (SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (canonicalBundle sY) 1)
  exact @asIso _ _ _ _ (Stacks.Chow.pullbackDualMap e.hom (canonicalBundle sY)) hdual ≪≫
    ((Stacks.AlgebraicGeometry.ReflexiveModules.dualFunctor X).mapIso
      (canonicalBundle_isoPullback sX sY e hc).op).symm

section Transport

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [MMP.Mori.IsVariety k sY]
variable [IsProper sX] [IsProper sY]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
variable [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

theorem canonicalSquareIs_of_iso (hsmX : IsSmoothScheme sX) (hsmY : IsSmoothScheme sY)
    (hdX : topologicalKrullDim X = 2) (hdY : topologicalKrullDim Y = 2)
    (e : X ≅ Y) (hc : e.hom ≫ sY = sX) {n : ℤ} (hn : CanonicalSquareIs sY n) :
    CanonicalSquareIs sX n := by
  letI := canonicalBundle_invertible sX hsmX hdX
  letI := canonicalBundle_invertible sY hsmY hdY
  let L := canonicalBundle sY
  let P := (Scheme.Modules.pullback e.hom).obj L
  letI := invertible_pair L L
  letI := invertible_pair P P
  have he := canonicalBundle_isoPullback sX sY e hc
  have hp : surfacePair sX hdX.le P P = surfacePair sY hdY.le L L := by
    unfold surfacePair
    exact (AlgebraicGeometry.intersectionNumber_congr_family k sX (𝟙 X) 2 hdX.le
      (show ![P, P] = (fun j : Fin 2 => (Scheme.Modules.pullback e.hom).obj (![L, L] j)) from
        funext fun j => by fin_cases j <;> rfl)).trans
      (AlgebraicGeometry.intersectionNumber_pullback_of_isIso k sX sY e.hom hc 2 hdX hdY.le _)
  apply (canonicalSquareIs_iff sX hdX.le n).2
  rw [← surfacePair_congr_left sX hdX.le (canonicalBundle sX) he,
    ← surfacePair_congr_right sX hdX.le P he]
  exact hp.trans ((canonicalSquareIs_iff sY hdY.le n).1 hn)

theorem hasAmpleAnticanonicalDivisor_of_iso
    (hsmX : IsSmoothScheme sX) (hsmY : IsSmoothScheme sY)
    (hdX : topologicalKrullDim X = 2) (hdY : topologicalKrullDim Y = 2)
    (e : X ≅ Y) (hc : e.hom ≫ sY = sX)
    (ha : HasAmpleAnticanonicalDivisor sY) : HasAmpleAnticanonicalDivisor sX := by
  obtain ⟨hω, hA, ha⟩ := (hasAmpleAnticanonicalDivisor_iff_intrinsic sY hsmY hdY).1 ha
  letI := hω
  letI := hA
  letI := canonicalBundle_invertible sX hsmX hdX
  have eA := anticanonicalBundle_isoPullback sX sY e hc
  letI := invertible_of_iso eA
  have hp : Scheme.Modules.IsAmple X ((Scheme.Modules.pullback e.hom).obj (anticanonicalBundle sY)) :=
    Scheme.Modules.isAmple_pullback_of_isIso e.hom _
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Y _).2 ha)
  exact (hasAmpleAnticanonicalDivisor_iff_intrinsic sX hsmX hdX).2
    ⟨inferInstance, inferInstance,
      (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).1
        (Scheme.Modules.isAmple_of_iso eA hp)⟩

end Transport

end DelPezzo
