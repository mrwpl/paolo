import FanoThreefolds.NativeGenusSevenConstructionFlagCharts

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Flag
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {n : ℕ}

def regularRows (L : Fin n → Lin k) : Prop := ∀ t : Fin 16, Jets.Full (evaluateRow t ∘ L)
abbrev relativeRing (L : Fin n → Lin k) (t : Fin 16) := Jets.Ring (evaluateRow t ∘ L)
def quotientMap (L : Fin n → Lin k) (t : Fin 16) : MvPolynomial (Fin 15) k →+* relativeRing L t :=
  (Ideal.Quotient.mk _).comp (graphAlgebra t).toRingHom

variable (L : Fin n → Lin k) {Y : Scheme.{u}} (j : Y ⟶ Plane k) [IsClosedImmersion j]
    (ker : j.ker = cut L)

include ker in
theorem quotientMap_kernel (t : Fin 16) :
    RingHom.ker (quotientMap L t) = RingHom.ker (chartPresentation j t) := by
  let J := Ideal.span (Set.range (dehomLin t ∘ L))
  have h : J.map (graphAlgebra t).toRingHom = Ideal.span (Set.range (evaluateRow t ∘ L)) := by
    dsimp only [J]
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [quotientMap, ← RingHom.comap_ker, Ideal.mk_ker, ← h,
    Ideal.comap_map_of_surjective' (graphAlgebra t).toRingHom (graphAlgebra_surjective t) J,
    cut_kernel L j ker t, sup_comm]

def cutChart (t : Fin 16) : relativeRing L t ≃+* Γ(Y,subschemeChart j t) :=
  Frame.samePresentation (quotientMap L t) (chartPresentation j t)
    (Ideal.Quotient.mk_surjective.comp (graphAlgebra_surjective t))
    (chartPresentation_surjective j t) (quotientMap_kernel L j ker t)

theorem cutChart_over (t : Fin 16) :
    ((j ≫ projToSpecCoeff k 15).appLE ⊤ (subschemeChart j t) le_top).hom.comp
      (Jets.coeffEquiv k).toRingHom =
        (cutChart L j ker t).toRingHom.comp (algebraMap k (relativeRing L t)) := by
  apply RingHom.ext
  intro a
  have h : quotientMap L t (C a) = algebraMap k (relativeRing L t) a :=
    congrArg (Ideal.Quotient.mk _) ((graphAlgebra t).commutes a)
  have e : cutChart L j ker t (quotientMap L t (C a)) = chartPresentation j t (C a) :=
    Frame.samePresentation_apply _ _ _ _ _ _
  exact (chartPresentation_C j t a).symm.trans (e.symm.trans (congrArg (cutChart L j ker t) h))

include ker in
theorem regularRows_of_smooth {d : ℕ} (count : d+n=10) (s : Smooth (j ≫ projToSpecCoeff k 15))
    (dim : topologicalKrullDim Y ≤ d) : regularRows L := by
  letI := s
  intro t
  exact Jets.full_of_affine_expected (j ≫ projToSpecCoeff k 15) _ _ (cutChart L j ker t)
    (cutChart_over L j ker t) (isAffineOpen_subschemeChart j t)
    (((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 10)).trans count.symm) dim

include ker in
theorem smooth_of_regularRows [IsAlgClosed k] (h : regularRows L) :
    SmoothOfRelativeDimension (10-n) (j ≫ projToSpecCoeff k 15) := by
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension (10-n))
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (10-n)))
    (fun t : Fin 16 => ⟨subschemeChart j t, isAffineOpen_subschemeChart j t⟩)
    (iSup_subschemeChart_eq_top j) fun t => ?_
  have sz : Nat.card Vars.{u} = 10 := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 10)
  exact sz ▸ Jets.locally_of_affine_full (j ≫ projToSpecCoeff k 15) _ _ (cutChart L j ker t)
    (cutChart_over L j ker t) (h t)

def stepIdeal {Z : Scheme.{u}} (i : Z ⟶ Plane k) (l : Lin k) :=
  (PanelG.RegularCut.equationIdeal l).comap i

inductive SmoothFlag {G : Scheme.{u}} (b : G ⟶ Plane k) (r : ℕ) :
    ∀ {Z : Scheme.{u}}, (Z ⟶ Plane k) → ℕ → Prop where
  | base : SmoothFlag b r b r
  | cut {Z : Scheme.{u}} {i : Z ⟶ Plane k} {d : ℕ} (prev : SmoothFlag b r i (d+1))
      (l : Lin k) (smooth : SmoothOfRelativeDimension d
        ((stepIdeal i l).subschemeι ≫ i ≫ projToSpecCoeff k 15)) :
      SmoothFlag b r ((stepIdeal i l).subschemeι ≫ i) d

theorem SmoothFlag.closed {G Z : Scheme.{u}} {b : G ⟶ Plane k} [IsClosedImmersion b]
    {i : Z ⟶ Plane k} {r d : ℕ} (h : SmoothFlag b r i d) : IsClosedImmersion i := by
  induction h with
  | base => infer_instance
  | cut _ _ _ ih =>
    letI := ih
    infer_instance

theorem SmoothFlag.smoothDim {G Z : Scheme.{u}} {b : G ⟶ Plane k} {i : Z ⟶ Plane k}
    {r d : ℕ} (h : SmoothFlag b r i d) (sm : SmoothOfRelativeDimension r (b ≫ projToSpecCoeff k 15)) :
    SmoothOfRelativeDimension d (i ≫ projToSpecCoeff k 15) := by
  cases h with
  | base => exact sm
  | cut _ _ s => rwa [Category.assoc]

theorem flag_of_regularRows [IsAlgClosed k] [CharZero k] {n : ℕ} (l : Fin n → Lin k)
    (h : regularRows l) (hn : n ≤ 10) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Plane k), IsClosedImmersion i ∧ i.ker = cut l ∧
      SmoothFlag (spinorIdeal k).subschemeι 10 i (10-n) := by
  induction n with
  | zero => exact ⟨_,_,inferInstance, by simp only [cut,iSup_of_empty,sup_bot_eq,
      Scheme.IdealSheafData.ker_subschemeι],.base⟩
  | succ n ih =>
    obtain ⟨c, good⟩ := Jets.simultaneous_shortening (fun _ : Fin 16 => Vars.{u}) evaluateRow l h
    obtain ⟨Z,i,ci,hi,hflag⟩ := ih (Jets.shorter l c) good (by omega)
    letI := ci
    let D := stepIdeal i (l 0)
    let p := D.subschemeι ≫ i
    letI : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ i))
    have hp : p.ker = cut l := by
      rw [cut_shorten l c, ← hi]
      change (D.subschemeι ≫ i).ker = i.ker ⊔ PanelG.RegularCut.equationIdeal (l 0)
      rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι]
      exact (Stacks.IdealSheaf.map_comap_of_isClosedImmersion _ _).trans (sup_comm _ _)
    have sm := smooth_of_regularRows l p hp h
    have prev : SmoothFlag (spinorIdeal k).subschemeι 10 i ((10-(n+1))+1) :=
      (show 10-n = (10-(n+1))+1 by omega) ▸ hflag
    refine ⟨_,p,inferInstance,hp,.cut prev (l 0) ?_⟩
    simpa only [p, Category.assoc] using sm

include ker in
/-- Recombining the given original-field hyperplanes provides a smooth flag
with precisely their original final scheme-theoretic ideal. -/
theorem supplied_flag [IsAlgClosed k] [CharZero k] {d : ℕ} (count : d+n=10)
    (sm : Smooth (j ≫ projToSpecCoeff k 15)) (dim : topologicalKrullDim Y ≤ d) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Plane k), IsClosedImmersion i ∧ i.ker = cut L ∧
      SmoothFlag (spinorIdeal k).subschemeι 10 i d := by
  obtain ⟨Z,i,ci,hi,hf⟩ := flag_of_regularRows L (regularRows_of_smooth L j ker count sm dim) (by omega)
  exact ⟨Z,i,ci,hi,(show 10-n=d by omega) ▸ hf⟩

end
end FanoThreefolds.PanelE.GenusSeven.Flag
