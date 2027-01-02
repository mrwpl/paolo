import RationalCurves.JetAlgebra.MixedPowerFiltration

/-! The actual coherent double-filtration factors. The inner piece is the
image of the mixed product inside I^p/I^(p+1); its successive cokernel
retains torsion. Finite rank and degree sums follow from the weight cutoff.
The affine dictionary and negative-line generator epimorphisms are further
obligations; no generation/degree bound is postulated here. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace HomogeneousFamily
variable {Y : Scheme.{u}} {S : Y.GradedQCAlgebra} {ι κ : Type}
  [Fintype ι] [Fintype κ] (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)

def mixedQuotientMap (p i m : ℕ) : (F.mixedPower G p i m).1 ⟶ F.powerFactor p m :=
  F.mixedToPower G p i m ≫ cokernel.π (F.powerStep p m)

def innerPiece (p i m : ℕ) : Y.Modules := image (F.mixedQuotientMap G p i m)

def innerStep (p i m : ℕ) : F.innerPiece G p (i+1) m ⟶ F.innerPiece G p i m :=
  image.lift
    { I := F.innerPiece G p i m
      m := image.ι (F.mixedQuotientMap G p i m)
      e := F.mixedStep G p i m ≫ factorThruImage (F.mixedQuotientMap G p i m)
      fac := by
        rw [Category.assoc, image.fac]
        dsimp only [mixedQuotientMap]
        rw [← Category.assoc, F.mixedStep_toPower] }

@[reassoc (attr := simp)]
theorem innerStep_comp (p i m : ℕ) :
    F.innerStep G p i m ≫ image.ι (F.mixedQuotientMap G p i m) =
      image.ι (F.mixedQuotientMap G p (i+1) m) := image.lift_fac _

instance innerStep_mono (p i m : ℕ) : Mono (F.innerStep G p i m) := by
  have : Mono (F.innerStep G p i m ≫ image.ι (F.mixedQuotientMap G p i m)) := by
    rw [F.innerStep_comp]
    infer_instance
  exact mono_of_mono (F.innerStep G p i m) (image.ι (F.mixedQuotientMap G p i m))

def innerZeroIso (p m : ℕ) : F.innerPiece G p 0 m ≅ F.powerFactor p m := by
  have : Epi (F.mixedQuotientMap G p 0 m) := by
    dsimp only [mixedQuotientMap]
    erw [F.mixedToPower_zero, Category.id_comp]
    infer_instance
  have := epi_image_of_epi (F.mixedQuotientMap G p 0 m)
  have := isIso_of_mono_of_epi (image.ι (F.mixedQuotientMap G p 0 m))
  exact asIso (image.ι (F.mixedQuotientMap G p 0 m))

instance innerPiece_coherent [IsLocallyNoetherian Y]
    [∀ j, (F.source j).IsQuasicoherent] [∀ j, (G.source j).IsQuasicoherent]
    (p i m : ℕ) [(S.part m).IsCoherent] : (F.innerPiece G p i m).IsCoherent := by
  have := F.mixedPower_quasicoherent G (fun j => inferInstance) (fun j => inferInstance) p i m
  have hc : (F.powerFactor p m).IsCoherent := inferInstance
  have : (F.powerFactor p m).IsQuasicoherent := hc.quasicoherent
  have : (F.innerPiece G p i m).IsQuasicoherent := isQuasicoherent_image (F.mixedQuotientMap G p i m)
  exact isCoherent_of_mono (image.ι (F.mixedQuotientMap G p i m))

theorem innerPiece_cutoff (d e : ℕ) (hF : ∀ j, d ≤ F.weight j) (hG : ∀ j, e ≤ G.weight j)
    (p i m : ℕ) (h : m < p*d+i*e) : IsZero (F.innerPiece G p i m) := by
  have hz := F.mixedPower_cutoff G d e hF hG p i m h
  exact IsZero.of_iso (isZero_zero _) (imageZero' (hz.eq_of_src (F.mixedQuotientMap G p i m) 0))

def coherentDoubleFactor (p i m : ℕ) : Y.Modules := cokernel (F.innerStep G p i m)

instance coherentDoubleFactor_coherent [IsLocallyNoetherian Y]
    [∀ j, (F.source j).IsQuasicoherent] [∀ j, (G.source j).IsQuasicoherent]
    (p i m : ℕ) [(S.part m).IsCoherent] : (F.coherentDoubleFactor G p i m).IsCoherent :=
  coherent_cokernel (F.innerStep G p i m)

def mixedToDoubleFactor (p i m : ℕ) :
    (F.mixedPower G p i m).1 ⟶ F.coherentDoubleFactor G p i m :=
  factorThruImage (F.mixedQuotientMap G p i m) ≫ cokernel.π (F.innerStep G p i m)

instance mixedToDoubleFactor_epi (p i m : ℕ) : Epi (F.mixedToDoubleFactor G p i m) := by
  dsimp only [mixedToDoubleFactor]
  infer_instance

theorem coherentDoubleFactor_cutoff (d e : ℕ)
    (hF : ∀ j, d ≤ F.weight j) (hG : ∀ j, e ≤ G.weight j)
    (p i m : ℕ) (h : m < p*d+i*e) : IsZero (F.coherentDoubleFactor G p i m) := by
  have hz := F.innerPiece_cutoff G d e hF hG p i m h
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (cokernel.π (F.innerStep G p i m))).1
  erw [Category.comp_id, comp_zero]
  exact hz.eq_of_src _ _

end HomogeneousFamily

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)
  {S : C.toScheme.GradedQCAlgebra} {ι κ : Type} [Fintype ι] [Fintype κ]
  (F : HomogeneousFamily S ι) (G : HomogeneousFamily S κ)
  [∀ j, (F.source j).IsQuasicoherent] [∀ j, (G.source j).IsQuasicoherent]

theorem powerFactor_degree_sum (hG : ∀ j, 1 ≤ G.weight j) (p m : ℕ) [(S.part m).IsCoherent] :
    coherentDegree C (F.powerFactor p m) = ∑ i ∈ Finset.range (m+1),
      coherentDegree C (F.coherentDoubleFactor G p i m) := by
  calc
    _ = coherentDegree C (F.innerPiece G p 0 m) := (coherentDegree_iso C (F.innerZeroIso G p m)).symm
    _ = _ := coherent_filtration_degree C (fun i => F.innerPiece G p i m)
      (fun i => F.innerStep G p i m) (fun i => F.innerStep_mono G p i m) (m+1)
      (F.innerPiece_cutoff G 0 1 (fun _ => Nat.zero_le _) hG p (m+1) m (by omega))

theorem powerFactor_rank_sum (hG : ∀ j, 1 ≤ G.weight j) (p m : ℕ) [(S.part m).IsCoherent] :
    coherentRank (F.powerFactor p m) = ∑ i ∈ Finset.range (m+1),
      coherentRank (F.coherentDoubleFactor G p i m) := by
  calc
    _ = coherentRank (F.innerPiece G p 0 m) := (coherentRank_iso (F.innerZeroIso G p m)).symm
    _ = _ := coherent_filtration_rank C (fun i => F.innerPiece G p i m)
      (fun i => F.innerStep G p i m) (fun i => F.innerStep_mono G p i m) (m+1)
      (F.innerPiece_cutoff G 0 1 (fun _ => Nat.zero_le _) hG p (m+1) m (by omega))

theorem coherent_double_degree_sum (d : ℕ) (hF : ∀ j, d ≤ F.weight j)
    (hG : ∀ j, 1 ≤ G.weight j) (N m : ℕ) (hN : m < N*d) [(S.part m).IsCoherent] :
    coherentDegree C (S.part m) = ∑ p ∈ Finset.range N, ∑ i ∈ Finset.range (m+1),
      coherentDegree C (F.coherentDoubleFactor G p i m) := by
  rw [generated_power_degree_sum C F d hF N m hN]
  exact Finset.sum_congr rfl fun p _ => powerFactor_degree_sum C F G hG p m

theorem coherent_double_rank_sum (d : ℕ) (hF : ∀ j, d ≤ F.weight j)
    (hG : ∀ j, 1 ≤ G.weight j) (N m : ℕ) (hN : m < N*d) [(S.part m).IsCoherent] :
    coherentRank (S.part m) = ∑ p ∈ Finset.range N, ∑ i ∈ Finset.range (m+1),
      coherentRank (F.coherentDoubleFactor G p i m) := by
  rw [generated_power_rank_sum C F d hF N m hN]
  exact Finset.sum_congr rfl fun p _ => powerFactor_rank_sum C F G hG p m

end
end RationalCurves.JetAlgebra
