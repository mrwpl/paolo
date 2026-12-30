import RationalCurves.AmbientPolarization
import RationalCurves.BasisIso

/-! Sections of the actual graded pieces of the ambient algebra on
framed affine opens, in the weighted tensor coordinates. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {C : Scheme.{u}} {L : C.Modules} [L.IsLineBundle] (k : ℕ) [NeZero k] (r m : ℕ)
  {U V A B : C.Opens} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U) (ha : IsAffineOpen A)

def coefficients :
    Γ((algebra L k r).part m,A) →ₗ[Γ(C,A)] (Weights.jet k).space Γ(C,A) r m where
  toFun z := ⟨localPoly k r h a ha ((algebra L k r).ofPiece A m z),
    (local_weight k r h a ha m _).mp ⟨z,rfl⟩⟩
  map_add' z w := Subtype.ext (by
    let S := algebra L k r
    change localPoly k r h a ha (S.ofPiece A m (z+w)) =
      localPoly k r h a ha (S.ofPiece A m z) + localPoly k r h a ha (S.ofPiece A m w)
    rw [show S.ofPiece A m (z+w) = S.ofPiece A m z + S.ofPiece A m w from
      map_add (DirectSum.of (S.sectionsPiece A) m) z w,map_add])
  map_smul' t z := Subtype.ext (by
    let S := algebra L k r
    change localPoly k r h a ha (S.ofPiece A m (t • z)) =
      t • localPoly k r h a ha (S.ofPiece A m z)
    rw [← S.sectionsUnitHom_mul_ofPiece,map_mul,local_scalar,MvPolynomial.smul_eq_C_mul])

theorem coefficients_bijective : Function.Bijective (coefficients k r m h a ha) := by
  constructor
  · intro s t e
    exact (algebra L k r).ofPiece_injective A m
      ((localPoly k r h a ha).injective (congrArg Subtype.val e))
  · intro q
    obtain ⟨w,hw⟩ := (localPoly k r h a ha).surjective q.val
    have hm : w ∈ (algebra L k r).sectionsGrading A m := by
      apply (local_weight k r h a ha m w).mpr
      rw [hw]
      exact q.property
    obtain ⟨s,rfl⟩ := hm
    exact ⟨s,Subtype.ext hw⟩

def pieceChart :
    Γ((algebra L k r).part m,A) ≃ₗ[Γ(C,A)] (Weights.jet k).space Γ(C,A) r m :=
  LinearEquiv.ofBijective _ (coefficients_bijective k r m h a ha)

theorem piece_res (hb : IsAffineOpen B) (t : B ≤ A) (s : Γ((algebra L k r).part m,A)) :
    pieceChart k r m h (t.trans a) hb (((algebra L k r).part m).res t s) =
      (Weights.jet k).restrictPolynomial (restriction t) m r (pieceChart k r m h a ha s) := by
  apply Subtype.ext
  have e := polynomial_res k r h a ha hb t ((algebra L k r).ofPiece A m s)
  rw [Scheme.GradedQCAlgebra.sectionsRestrictHom_ofPiece] at e
  exact e

theorem piece_change (g : IsFrame L V y) (b : A ≤ V) (z : Γ(C,A))
    (e : L.res a x = z • L.res b y) (s : Γ((algebra L k r).part m,A)) :
    (pieceChart k r m h a ha s).val =
      Jets.rescale z (pieceChart k r m g b ha s).val :=
  polynomial_change k r h a ha g b z e _

end
end RationalCurves.Ambient
