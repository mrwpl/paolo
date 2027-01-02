import RationalCurves.JetAlgebra.JetSectionMultiplication

/-! The actual combined high/radial homogeneous family, its actual local
source frames, and the single affine generator ideal. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

def fullRelationFamily (k b : ℕ) :
    HomogeneousFamily (fullJetAlgebra X C f k) (highLabels X k b ⊕ radialLabels X k b) where
  weight := Sum.elim (fullHighFamily X C f k b).weight (fullRadialFamily X C f k b).weight
  source := Sum.elim (fullHighFamily X C f k b).source (fullRadialFamily X C f k b).source
  arrow i := match i with
    | .inl i => (fullHighFamily X C f k b).arrow i
    | .inr i => (fullRadialFamily X C f k b).arrow i

theorem fullRelationFamily_source_quasicoherent (k b : ℕ)
    (i : highLabels X k b ⊕ radialLabels X k b) :
    ((fullRelationFamily X C f k b).source i).IsQuasicoherent := by
  cases i with
  | inl i => exact fullHighFamily_source_quasicoherent X C f k b i
  | inr i => exact fullRadialFamily_source_quasicoherent X C f k b i

variable (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b : ℕ)

def fullRelationFrame (i : highLabels X k b ⊕ radialLabels X k b) :
    Γ((fullRelationFamily X C f k b).source i,V.1) :=
  match i with
  | .inl _ => fullCurveDualFrame X C f U V hf ha
  | .inr _ => tensorSections (dual (fullCurveLine X C f)) (dual (fullCurveLine X C f)) V.1
      (fullCurveDualFrame X C f U V hf ha) (fullCurveDualFrame X C f U V hf ha)

theorem fullRelationFrame_isFrame (i : highLabels X k b ⊕ radialLabels X k b) :
    IsFrame ((fullRelationFamily X C f k b).source i) V.1 (fullRelationFrame X C f U V hf ha k b i) := by
  cases i with
  | inl i => exact fullCurveDualFrame_isFrame X C f U V hf ha
  | inr i => exact fullRadialSourceFrame_isFrame X C f U V hf ha

def fullRelationFrameGenerator (i : highLabels X k b ⊕ radialLabels X k b) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
      (fullConeSection X C f) (fullConeSection_over X C f) V.1) k :=
  Sum.elim (fullHighFrameGenerator X C f U V hf ha k b)
    (fullRadialFrameGenerator X C f U V hf ha k b) i

theorem fullRelationFrameGenerator_eq (i : highLabels X k b ⊕ radialLabels X k b) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullRelationFrameGenerator X C f U V hf ha k b i =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V ((fullRelationFamily X C f k b).weight i)
        (((fullRelationFamily X C f k b).arrow i).app V.1 (fullRelationFrame X C f U V hf ha k b i)) := by
  cases i <;> rfl

theorem fullRelationFrameGenerator_mem_grading (i : highLabels X k b ⊕ radialLabels X k b) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullRelationFrameGenerator X C f U V hf ha k b i ∈
      BasedJetAlgebra.grading (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
        ((fullRelationFamily X C f k b).weight i) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  rw [fullRelationFrameGenerator_eq]
  exact jetLinearPiece.jetSection_mem_grading _ _ _ _ _ _ _

theorem fullAffineRelationIdeal_eq_span :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    fullAffineHighIdeal X C f U V hf ha k b ⊔ fullAffineRadialIdeal X C f U V hf ha k b =
      Ideal.span (Set.range (fullRelationFrameGenerator X C f U V hf ha k b)) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  rw [fullAffineHighIdeal,fullAffineRadialIdeal,← Ideal.span_union]
  congr 1
  ext x
  constructor
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr i => exact Or.inr ⟨i,rfl⟩

end
end RationalCurves.JetAlgebra
