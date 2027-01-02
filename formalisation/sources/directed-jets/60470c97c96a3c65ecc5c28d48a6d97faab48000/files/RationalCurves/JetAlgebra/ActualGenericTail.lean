import RationalCurves.JetAlgebra.ClearedGenericNilpotence
import RationalCurves.JetAlgebra.AffineAnnihilatorRank
import RationalCurves.JetAlgebra.DoubleFactorIdealKernel
import RationalCurves.JetAlgebra.ConeDoubleFiltration

/-! Apply denominator-cleared generic nilpotence to the actual high/radial
jet ideals and actual coherent double factors. The same nonzero base
function annihilates every factor in the radial tail, uniformly in both
weight and high-power index. Localization then gives the actual rank-zero
tail. Failure of density below concerns the actual affine jet spectrum. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b : ℕ)

theorem fullDoubleFactor_affine_annihilator (c : Γ(C.toScheme,V.1)) (M : ℕ)
    (hc : letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      ∀ x ∈ (fullAffineRadialIdeal X C f U V hf ha k b)^M,
        algebraMap Γ(C.toScheme,V.1) (BasedJetAlgebra
          (relativeJetScheme.augmentation (fullTwistedCone X C f)
            (fullConeSection X C f) (fullConeSection_over X C f) V.1) k) c * x ∈
          fullAffineHighIdeal X C f U V hf ha k b)
    (p i m : ℕ) (hi : M ≤ i) :
    ∀ z : Γ(fullCoherentDoubleFactor X C f k b p i m,V.1), c • z = 0 := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  let B := BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
    (fullConeSection X C f) (fullConeSection_over X C f) V.1) k
  let F := fullHighFamily X C f k b
  let G := fullRadialFamily X C f k b
  let I := fullAffineHighIdeal X C f U V hf ha k b
  let J := fullAffineRadialIdeal X C f U V hf ha k b
  let eF : ∀ j, Γ(F.source j,V.1) := fun _ => fullCurveDualFrame X C f U V hf ha
  let eG : ∀ j, Γ(G.source j,V.1) := fun _ => tensorSections (dual (fullCurveLine X C f))
    (dual (fullCurveLine X C f)) V.1 (fullCurveDualFrame X C f U V hf ha)
      (fullCurveDualFrame X C f U V hf ha)
  let js := jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
    (fullConeSection_over X C f) k V m
  let φ := F.mixedToDoubleFactor G p i m
  letI : ((F.mixedPower G p i m).1).IsQuasicoherent := F.mixedPower_quasicoherent G
    (fullHighFamily_source_quasicoherent X C f k b)
    (fullRadialFamily_source_quasicoherent X C f k b) p i m
  letI : (F.coherentDoubleFactor G p i m).IsQuasicoherent :=
    (fullCoherentDoubleFactor_coherent X C f k b p i m).quasicoherent
  intro z
  obtain ⟨x,hx⟩ := affine_epi_sections_surjective φ V z
  have hmem : js ((F.mixedPower G p i m).2.app V.1 x) ∈ I^p * J^i :=
    (fullHighRadialMixedSection_iff X C f k V U hf ha b p i m _).mp ⟨x,rfl⟩
  have ht := cleared_filtration_tail I J (algebraMap Γ(C.toScheme,V.1) B c) M p i hc hi hmem
  have he : js ((F.mixedPower G p i m).2.app V.1 (c • x)) =
      algebraMap Γ(C.toScheme,V.1) B c * js ((F.mixedPower G p i m).2.app V.1 x) :=
    (congrArg js (Hom.app_smul (F.mixedPower G p i m).2 c x)).trans
      (jetLinearPiece.jetSection_smul _ _ _ _ _ _ c _)
  have hz : φ.app V.1 (c • x) = 0 := by
    apply (fullDoubleFactor_zero_iff_ideal X C f k V F G eF eG
      (fullHighFamily_source_quasicoherent X C f k b)
      (fullRadialFamily_source_quasicoherent X C f k b)
      (fun _ => fullCurveDualFrame_isFrame X C f U V hf ha)
      (fun _ => fullRadialSourceFrame_isFrame X C f U V hf ha) p i m (c • x)).mpr
    exact Eq.mpr (congrArg (fun y : B => y ∈ I^p * J^(i+1) ⊔ I^(p+1)) he)
      (Ideal.mem_sup_right ht)
  exact (congrArg (fun t => c • t) hx.symm).trans ((Hom.app_smul φ c x).symm.trans hz)

theorem fullDoubleFactor_rank_tail_of_nondense (hV : Nonempty V.1)
    (h : letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      closure (PrimeSpectrum.comap (algebraMap Γ(C.toScheme,V.1) (BasedJetAlgebra
        (relativeJetScheme.augmentation (fullTwistedCone X C f)
          (fullConeSection X C f) (fullConeSection_over X C f) V.1) k)) ''
        (PrimeSpectrum.zeroLocus (fullAffineHighIdeal X C f U V hf ha k b : Set _) \
          PrimeSpectrum.zeroLocus (fullAffineRadialIdeal X C f U V hf ha k b : Set _))) ≠ Set.univ) :
    ∃ M : ℕ, 0 < M ∧ ∀ p i m : ℕ, M ≤ i →
      coherentRank (fullCoherentDoubleFactor X C f k b p i m) = 0 := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI : Nonempty V.1 := hV
  have hJ : (fullAffineRadialIdeal X C f U V hf ha k b).FG :=
    Submodule.fg_span (Set.finite_range _)
  obtain ⟨c,hc,M,hM,ht⟩ := cleared_power_of_nondense_image
    (fullAffineHighIdeal X C f U V hf ha k b) (fullAffineRadialIdeal X C f U V hf ha k b) hJ h
  refine ⟨M,hM,fun p i m hi => ?_⟩
  letI : (fullCoherentDoubleFactor X C f k b p i m).IsQuasicoherent :=
    (fullCoherentDoubleFactor_coherent X C f k b p i m).quasicoherent
  exact coherentRank_zero_of_affine_annihilator _ V hV c hc
    (fullDoubleFactor_affine_annihilator X C f U V hf ha k b c M ht p i m hi)

end
end RationalCurves.JetAlgebra
