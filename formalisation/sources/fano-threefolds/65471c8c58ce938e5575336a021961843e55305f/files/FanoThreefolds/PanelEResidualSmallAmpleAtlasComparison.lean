import FanoThreefolds.PanelEResidualSmallAmpleAtlasCharts
import FanoThreefolds.PanelEResidualSmallAmpleChartGenerator

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open scoped TensorProduct
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (isAffineOpen_subschemeChart iSup_subschemeChart_eq_top)
open FanoThreefolds.PanelE.PointProjAtlas

namespace FanoThreefolds.PanelE.SmallAmpleAtlas

universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n m : ℕ} (d : Fin m → ℕ) (F : ∀ l, polyGrading k n (d l))
  (K : Type v) [Field K] [Algebra k K]

abbrev extended := extendForms d F (algebraMap k K)

def overlapRing (a b : Fin (n+1)) :
    openRingChange (atlasStructure d F) (atlasStructure d (extended d F K))
      (atlasOpen d F a ⊓ atlasOpen d F b) (atlasOpen d (extended d F K) a ⊓ atlasOpen d (extended d F K) b) :=
  (exists_atlasOverlapChange d F K a b).choose

/-- Changes of affine sections linear over the actual coordinate rings. Such
changes are closed under the sheaf tensor product and supply the complete-system
comparison just by forgetting to the two ground fields. -/
structure Comparison (L : (atlasScheme d F).Modules) (M : (atlasScheme d (extended d F K)).Modules) where
  piece (a : Fin (n+1)) : ChartChange (atlasPieceRingChange d F K a) L M
  overlap (a b : Fin (n+1)) : ChartChange (overlapRing d F K a b) L M
  left (a b : Fin (n+1)) (x : Γ(L,atlasOpen d F a)) :
    original (overlapRing d F K a b) (overlap a b) (L.presheaf.map (homOfLE inf_le_left).op x) =
      M.presheaf.map (homOfLE inf_le_left).op (original (atlasPieceRingChange d F K a) (piece a) x)
  right (a b : Fin (n+1)) (x : Γ(L,atlasOpen d F b)) :
    original (overlapRing d F K a b) (overlap a b) (L.presheaf.map (homOfLE inf_le_right).op x) =
      M.presheaf.map (homOfLE inf_le_right).op (original (atlasPieceRingChange d F K b) (piece b) x)

variable {d F K} {L : (atlasScheme d F).Modules} {M : (atlasScheme d (extended d F K)).Modules}

def fromField (c : PointCover.LocalComparison (atlasStructure d F) (atlasStructure d (extended d F K))
    L M (atlasOpen d F) (atlasOpen d (extended d F K)))
    (p : ∀ a, ∃ f : ChartChange (atlasPieceRingChange d F K a) L M,
      ∀ x : Γ(L,atlasOpen d F a), original (atlasPieceRingChange d F K a) f x =
        c.piece a (1 ⊗ₜ[k] (x : PointCover.Sec (atlasStructure d F) L (atlasOpen d F a))))
    (o : ∀ a b, ∃ f : ChartChange (overlapRing d F K a b) L M,
      ∀ x : Γ(L,atlasOpen d F a ⊓ atlasOpen d F b), original (overlapRing d F K a b) f x =
        c.overlap a b (1 ⊗ₜ[k] (x : PointCover.Sec (atlasStructure d F) L (atlasOpen d F a ⊓ atlasOpen d F b)))) :
    Comparison d F K L M where
  piece a := (p a).choose
  overlap a b := (o a b).choose
  left a b x := ((o a b).choose_spec _).trans <| (c.left a b x).trans <|
    congrArg (fun z => M.presheaf.map (homOfLE (inf_le_left :
      atlasOpen d (extended d F K) a ⊓ atlasOpen d (extended d F K) b ≤ _)).op z) ((p a).choose_spec x).symm
  right a b x := ((o a b).choose_spec _).trans <| (c.right a b x).trans <|
    congrArg (fun z => M.presheaf.map (homOfLE (inf_le_right :
      atlasOpen d (extended d F K) a ⊓ atlasOpen d (extended d F K) b ≤ _)).op z) ((p b).choose_spec x).symm

theorem Comparison.toField (C : Comparison d F K L M) :
    ∃ c : PointCover.LocalComparison (atlasStructure d F) (atlasStructure d (extended d F K))
      L M (atlasOpen d F) (atlasOpen d (extended d F K)),
      ∀ a x, c.piece a (1 ⊗ₜ[k] x) = original (atlasPieceRingChange d F K a) (C.piece a) x := by
  let p (a : Fin (n+1)) := fieldChange (atlasPieceRingChange d F K a) L M (C.piece a)
  let o (a b : Fin (n+1)) := fieldChange (overlapRing d F K a b) L M (C.overlap a b)
  refine ⟨{ piece := fun a => (p a).choose
            overlap := fun a b => (o a b).choose
            left := ?_
            right := ?_ }, fun a x => (p a).choose_spec x⟩
  · intro a b x
    exact ((o a b).choose_spec _).trans ((C.left a b x).trans (congrArg
      (fun z => M.presheaf.map (homOfLE (inf_le_left : atlasOpen d (extended d F K) a ⊓
        atlasOpen d (extended d F K) b ≤ _)).op z) ((p a).choose_spec x).symm))
  · intro a b x
    exact ((o a b).choose_spec _).trans ((C.right a b x).trans (congrArg
      (fun z => M.presheaf.map (homOfLE (inf_le_right : atlasOpen d (extended d F K) a ⊓
        atlasOpen d (extended d F K) b ≤ _)).op z) ((p b).choose_spec x).symm))

theorem Comparison.trivial (C : Comparison d F K L M) [L.IsQuasicoherent]
    [IsIntegral (atlasScheme d (extended d F K))] [UniversallyClosed (atlasStructure d (extended d F K))]
    (upper : M ≅ SheafOfModules.unit _) : Nonempty (L ≅ SheafOfModules.unit _) := by
  letI : ∀ a, Algebra Γ(atlasScheme d F,atlasOpen d F a)
      Γ(atlasScheme d (extended d F K),atlasOpen d (extended d F K) a) :=
    fun a => (CoefficientChange.ringMap (atlasPieceRingChange d F K a)).toAlgebra
  letI : ∀ a, Module.FaithfullyFlat Γ(atlasScheme d F,atlasOpen d F a)
      Γ(atlasScheme d (extended d F K),atlasOpen d (extended d F K) a) :=
    fun a => chartFaithfullyFlat (atlasPieceRingChange d F K a)
  obtain ⟨c,hc⟩ := C.toField
  exact residualSmallAmple_trivial_of_single_mixed_line (atlasStructure d F) (atlasStructure d (extended d F K))
    L M upper (atlasOpen d F) (atlasOpen d (extended d F K))
    (iSup_subschemeChart_eq_top (atlasInclusion d F)) (iSup_subschemeChart_eq_top (atlasInclusion d (extended d F K)))
    (fun a => isAffineOpen_subschemeChart (atlasInclusion d F) a) c C.piece (fun a x => (hc a x).symm)


end FanoThreefolds.PanelE.SmallAmpleAtlas
