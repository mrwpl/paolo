import RationalCurves.JetAlgebra.LinePowerDegree

/-! Rank and degree of finite sums of actual coherent sheaves. The split
complex below is the variable-summand version of the pinned
`powSuccShortComplex`; its cokernels and all torsion are retained. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

instance coherent_finite_sum {Y : Scheme.{u}} {J : Type} [Fintype J]
    (F : J → Y.Modules) [hF : ∀ j, (F j).IsCoherent] : (biproduct F).IsCoherent :=
  ⟨isQuasicoherent_biproduct_of_fintype F (fun j => (hF j).quasicoherent),
    isFiniteType_biproduct F (fun j => (hF j).finiteType)⟩

theorem isZero_empty_sum {Y : Scheme.{u}} (F : Fin 0 → Y.Modules) : IsZero (biproduct F) := by
  refine ⟨fun Z => ⟨⟨⟨0⟩, fun a => ?_⟩⟩, fun Z => ⟨⟨⟨0⟩, fun a => ?_⟩⟩⟩
  · exact biproduct.hom_ext' a 0 (fun j => j.elim0)
  · exact biproduct.hom_ext a 0 (fun j => j.elim0)

def sumSuccShortComplex {Y : Scheme.{u}} {n : ℕ} (F : Fin (n+1) → Y.Modules) :
    ShortComplex Y.Modules :=
  ShortComplex.mk (biproduct.ι F (Fin.last n))
    (biproduct.lift (fun j : Fin n => biproduct.π F j.castSucc)) (by
      apply biproduct.hom_ext
      intro j
      simp only [Category.assoc, biproduct.lift_π, zero_comp]
      exact biproduct.ι_π_ne F (Fin.ne_of_gt (Fin.castSucc_lt_last j)))

def sumSuccSplitting {Y : Scheme.{u}} {n : ℕ} (F : Fin (n+1) → Y.Modules) :
    (sumSuccShortComplex F).Splitting where
  r := biproduct.π F (Fin.last n)
  s := biproduct.desc (fun j : Fin n => biproduct.ι F j.castSucc)
  f_r := by simp [sumSuccShortComplex]
  s_g := by
    show biproduct.desc (fun j : Fin n => biproduct.ι F j.castSucc) ≫
      biproduct.lift (fun j : Fin n => biproduct.π F j.castSucc) = 𝟙 _
    apply biproduct.hom_ext'
    intro j
    apply biproduct.hom_ext
    intro k
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.id_comp]
    by_cases h : j = k
    · subst h
      simp
    · rw [biproduct.ι_π_ne _ (fun h' => h (Fin.castSucc_inj.mp h')), biproduct.ι_π_ne _ h]
  id := by
    show biproduct.π F (Fin.last n) ≫ biproduct.ι F (Fin.last n) +
      biproduct.lift (fun j : Fin n => biproduct.π F j.castSucc) ≫
      biproduct.desc (fun j : Fin n => biproduct.ι F j.castSucc) = 𝟙 _
    have h := biproduct.total (f := F)
    rw [Fin.sum_univ_castSucc] at h
    rw [biproduct.lift_desc]
    exact (add_comm _ _).trans h

theorem sumSuccShortComplex_shortExact {Y : Scheme.{u}} {n : ℕ}
    (F : Fin (n+1) → Y.Modules) : (sumSuccShortComplex F).ShortExact :=
  (sumSuccSplitting F).shortExact

theorem coherentRank_sum {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (n : ℕ) (F : Fin n → Y.Modules) [∀ j, (F j).IsCoherent] :
    coherentRank (biproduct F) = ∑ j, coherentRank (F j) := by
  induction n with
  | zero => simpa using coherentRank_zero_of_isZero _ (isZero_empty_sum F)
  | succ n ih =>
    let S := sumSuccShortComplex F
    have : S.X₁.IsCoherent := inferInstanceAs ((F (Fin.last n)).IsCoherent)
    have : S.X₂.IsCoherent := coherent_finite_sum F
    have : S.X₃.IsCoherent := coherent_finite_sum (fun j : Fin n => F j.castSucc)
    have h := coherentRank_add S (sumSuccShortComplex_shortExact F)
    change coherentRank (biproduct F) = coherentRank (F (Fin.last n)) +
      coherentRank (biproduct (fun j : Fin n => F j.castSucc)) at h
    rw [h, ih, Fin.sum_univ_castSucc]
    exact add_comm _ _

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

theorem coherentDegree_sum (n : ℕ) (F : Fin n → C.toScheme.Modules)
    [∀ j, (F j).IsCoherent] :
    coherentDegree C (biproduct F) = ∑ j, coherentDegree C (F j) := by
  induction n with
  | zero => simpa using coherentDegree_zero_of_isZero C _ (isZero_empty_sum F)
  | succ n ih =>
    let S := sumSuccShortComplex F
    have : S.X₁.IsCoherent := inferInstanceAs ((F (Fin.last n)).IsCoherent)
    have : S.X₂.IsCoherent := coherent_finite_sum F
    have : S.X₃.IsCoherent := coherent_finite_sum (fun j : Fin n => F j.castSucc)
    have h := coherentDegree_add C S (sumSuccShortComplex_shortExact F)
    change coherentDegree C (biproduct F) = coherentDegree C (F (Fin.last n)) +
      coherentDegree C (biproduct (fun j : Fin n => F j.castSucc)) at h
    rw [h, ih, Fin.sum_univ_castSucc]
    exact add_comm _ _

end
end RationalCurves.JetAlgebra
