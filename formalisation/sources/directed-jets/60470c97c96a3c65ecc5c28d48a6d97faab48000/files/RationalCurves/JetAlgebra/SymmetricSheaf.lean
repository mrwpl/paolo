import RationalCurves.JetAlgebra.SymmetricCoordinates
import RationalCurves.PolynomialSheafChart
import RationalCurves.BasisIso

/-! The weight piece of the actual weighted symmetric algebra is the
weighted tensor sheaf used in the monomial determinant calculation.
The comparison is glued from actual affine polynomial coordinates; its
independence follows from the same tangent-matrix substitution on both sides.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra.Symmetric
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
attribute [local instance] Scheme.weightedSymAlgebra.sectionsAlgebra

variable {Y : Scheme.{u}} {M : Y.Modules} [M.IsLocallyFree] [M.IsFiniteType]
  (k : ℕ) [NeZero k] (r m : ℕ) {U A B V : Y.Opens}
  (b : BundleFrame M U (Fin r)) (a : A ≤ U) (ha : IsAffineOpen A)

def coefficients :
    Γ((algebra M k).part m,A) →ₗ[Γ(Y,A)] (Weights.jet k).space Γ(Y,A) r m where
  toFun z := ⟨polys k b a ha ((algebra M k).ofPiece A m z),
    (polys_weight k b a ha m _).mp ⟨z,rfl⟩⟩
  map_add' z w := Subtype.ext (by
    let S := algebra M k
    change polys k b a ha (S.ofPiece A m (z+w)) =
      polys k b a ha (S.ofPiece A m z) + polys k b a ha (S.ofPiece A m w)
    rw [show S.ofPiece A m (z+w) = S.ofPiece A m z + S.ofPiece A m w from
      map_add (DirectSum.of (S.sectionsPiece A) m) z w, map_add])
  map_smul' t z := Subtype.ext (by
    let S := algebra M k
    change polys k b a ha (S.ofPiece A m (t • z)) = t • polys k b a ha (S.ofPiece A m z)
    rw [← S.sectionsUnitHom_mul_ofPiece, map_mul, polys_scalar, MvPolynomial.smul_eq_C_mul])

theorem coefficients_bijective : Function.Bijective (coefficients k r m b a ha) := by
  constructor
  · intro s t h
    exact (algebra M k).ofPiece_injective A m
      ((polys k b a ha).injective (congrArg Subtype.val h))
  · intro q
    obtain ⟨w,hw⟩ := (polys k b a ha).surjective q.val
    have hm : w ∈ (algebra M k).sectionsGrading A m := by
      apply (polys_weight k b a ha m w).mpr
      rw [hw]
      exact q.property
    obtain ⟨s,rfl⟩ := hm
    exact ⟨s,Subtype.ext hw⟩

def pieceChart :
    Γ((algebra M k).part m,A) ≃ₗ[Γ(Y,A)] (Weights.jet k).space Γ(Y,A) r m :=
  LinearEquiv.ofBijective _ (coefficients_bijective k r m b a ha)

theorem piece_res (hb : IsAffineOpen B) (h : B ≤ A) (s : Γ((algebra M k).part m,A)) :
    pieceChart k r m b (h.trans a) hb (((algebra M k).part m).res h s) =
      (Weights.jet k).restrictPolynomial (restriction h) m r (pieceChart k r m b a ha s) := by
  apply Subtype.ext
  have hh := polys_res k b a ha hb h ((algebra M k).ofPiece A m s)
  rw [Scheme.GradedQCAlgebra.sectionsRestrictHom_ofPiece] at hh
  exact hh

theorem piece_change (c : BundleFrame M V (Fin r)) (d : A ≤ V)
    (s : Γ((algebra M k).part m,A)) :
    pieceChart k r m c d ha s =
      (Weights.jet k).pull m ((b.basis A a).toMatrix (c.basis A d))
        (pieceChart k r m b a ha s) := by
  apply Subtype.ext
  exact polys_change k b a ha c d ((algebra M k).ofPiece A m s)

def pieceIso :
    Γ((Weights.jet k).weightedSheaf M r m,A) ≃ₗ[Γ(Y,A)] Γ((algebra M k).part m,A) :=
  ((Weights.jet k).chart m b a).trans (pieceChart k r m b a ha).symm

theorem pieceIso_formula (s : Γ((Weights.jet k).weightedSheaf M r m,A)) :
    pieceChart k r m b a ha (pieceIso k r m b a ha s) = (Weights.jet k).chart m b a s :=
  LinearEquiv.apply_symm_apply _ _

theorem pieceIso_independent (c : BundleFrame M V (Fin r)) (d : A ≤ V) :
    pieceIso k r m b a ha = pieceIso k r m c d ha := by
  apply LinearEquiv.ext
  intro s
  apply (pieceChart k r m c d ha).injective
  rw [piece_change k r m b a ha c d, pieceIso_formula, pieceIso_formula]
  exact ((Weights.jet k).chart_change m b c a d s).symm

theorem pieceIso_natural (hb : IsAffineOpen B) (h : B ≤ A)
    (s : Γ((Weights.jet k).weightedSheaf M r m,A)) :
    pieceIso k r m b (h.trans a) hb (((Weights.jet k).weightedSheaf M r m).res h s) =
      ((algebra M k).part m).res h (pieceIso k r m b a ha s) := by
  apply (pieceChart k r m b (h.trans a) hb).injective
  rw [pieceIso_formula, piece_res k r m b a ha hb h, pieceIso_formula]
  exact (Weights.jet k).chart_res m b a h s

variable (M)

def tensorBasis (hr : BundleRank M r) :
    BasisIso ((Weights.jet k).weightedSheaf M r m) ((algebra M k).part m) where
  good A := IsAffineOpen A ∧ RankOn M A r
  cover {U} {x} hx := by
    obtain ⟨V,hv,⟨b⟩⟩ := hr x
    obtain ⟨A,ha,hxA,hA⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show x ∈ U ⊓ V from ⟨hx,hv⟩)
    exact ⟨A,hxA,hA.trans inf_le_left,ha,⟨b.restrict (hA.trans inf_le_right)⟩⟩
  linear A h := pieceIso k r m (Classical.choice h.2) le_rfl h.1
  comm a b h s := by
    rw [pieceIso_independent k r m (Classical.choice b.2) le_rfl b.1 (Classical.choice a.2) h]
    exact pieceIso_natural k r m (Classical.choice a.2) le_rfl a.1 b.1 h s

def tensorIso (hr : BundleRank M r) :
    (Weights.jet k).weightedSheaf M r m ≅ (algebra M k).part m :=
  (tensorBasis M k r m hr).iso

end
end RationalCurves.JetAlgebra.Symmetric
