import RationalCurves.GradedSections

/-! The graded pieces of the polynomial algebra in the relative
Proj definition agree with the ambient weighted tensor sheaves.
Both coordinate changes are induced by the same linear substitution. -/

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

abbrev tensors (L : C.Modules) (k : ℕ) [NeZero k] (r m : ℕ) :=
  (Weights.jet k).weightedSheaf (copies L r) r m

def pieceIso :
    Γ(tensors L k r m,A) ≃ₗ[Γ(C,A)] Γ((algebra L k r).part m,A) :=
  ((Weights.jet k).chart m (Copies.frame r h) a).trans (pieceChart k r m h a ha).symm

theorem pieceIso_formula (s : Γ(tensors L k r m,A)) :
    pieceChart k r m h a ha (pieceIso k r m h a ha s) =
      (Weights.jet k).chart m (Copies.frame r h) a s :=
  LinearEquiv.apply_symm_apply _ _

theorem pieceIso_independent (g : IsFrame L V y) (b : A ≤ V) :
    pieceIso k r m h a ha = pieceIso k r m g b ha := by
  apply LinearEquiv.ext
  intro s
  apply (pieceChart k r m h a ha).injective
  rw [pieceIso_formula]
  apply Subtype.ext
  let z := g.coord b (L.res a x)
  have e : L.res a x = z • L.res b y := (g.coord_smul_frame b _).symm
  rw [piece_change k r m h a ha g b z e,pieceIso_formula]
  have t := (Weights.jet k).chart_change m (Copies.frame r g) (Copies.frame r h) b a s
  rw [Copies.matrix r g a b z h e] at t
  rw [t, Weights.pull_val, Copies.scalar_substitution]

theorem pieceIso_natural (hb : IsAffineOpen B) (t : B ≤ A) (s : Γ(tensors L k r m,A)) :
    pieceIso k r m h (t.trans a) hb ((tensors L k r m).res t s) =
      ((algebra L k r).part m).res t (pieceIso k r m h a ha s) := by
  apply (pieceChart k r m h (t.trans a) hb).injective
  rw [pieceIso_formula,piece_res k r m h a ha hb t,pieceIso_formula]
  exact (Weights.jet k).chart_res m (Copies.frame r h) a t s

variable (L)

def tensorBasis : BasisIso (tensors L k r m) ((algebra L k r).part m) where
  good A := IsAffineOpen A ∧ ∃ x : Γ(L,A), IsFrame L A x
  cover {U} {x} hx := by
    obtain ⟨V,hv,hu,h',s,hs⟩ := exists_affine_frame_le L hx
    exact ⟨V,h',hu,hv,s,hs⟩
  linear A h := pieceIso k r m h.2.choose_spec le_rfl h.1
  comm a b h s := by
    rw [pieceIso_independent k r m b.2.choose_spec le_rfl b.1 a.2.choose_spec h]
    exact pieceIso_natural k r m a.2.choose_spec le_rfl a.1 b.1 h s

def tensorIso : tensors L k r m ≅ (algebra L k r).part m := (tensorBasis L k r m).iso

variable {L}

theorem tensorIso_app (s : Γ(tensors L k r m,A)) :
    (tensorIso L k r m).hom.app A s = pieceIso k r m h a ha s := by
  have b : (tensorBasis L k r m).good A := ⟨ha,L.res a x,h.restrict a⟩
  refine ((tensorBasis L k r m).iso_on b s).trans ?_
  let p : ∃ y : Γ(L,A), IsFrame L A y := ⟨_,h.restrict a⟩
  exact DFunLike.congr_fun (pieceIso_independent k r m p.choose_spec le_rfl ha h a) s

theorem tensorIso_coordinates (s : Γ(tensors L k r m,A)) :
    localPoly k r h a ha ((algebra L k r).ofPiece A m ((tensorIso L k r m).hom.app A s)) =
      ((Weights.jet k).chart m (Copies.frame r h) a s).val := by
  rw [tensorIso_app k r m h a ha]
  exact congrArg Subtype.val (pieceIso_formula k r m h a ha s)

end
end RationalCurves.Ambient
