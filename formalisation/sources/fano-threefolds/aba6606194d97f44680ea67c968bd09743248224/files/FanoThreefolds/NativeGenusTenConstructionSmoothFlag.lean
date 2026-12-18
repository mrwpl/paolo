import FanoThreefolds.NativeGenusTenConstructionCutRing
import FanoThreefolds.APIGenusEightConstructionUnit24

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight
universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {n : ℕ}

/-- Row operations preserve the ideal on all fourteen projective opens.
The six pivot charts suffice only after imposing the adjoint ideal. -/
theorem cut_shorten {n : ℕ} (L : Fin (n+1) → Lin k) (c : Fin n → k) :
    cut L = cut (Jets.shorter L c) ⊔ PanelG.RegularCut.equationIdeal (L 0) := by
  have onCells (t : Fin 14) :
      (⨆ i, PanelG.RegularCut.equationIdeal (L i)).ideal (cell k t) =
        ((⨆ i, PanelG.RegularCut.equationIdeal (Jets.shorter L c i)) ⊔
          PanelG.RegularCut.equationIdeal (L 0)).ideal (cell k t) := by
    rw [Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,rowFamily_local,rowFamily_local,
      Jets.span_shorten (dehomLin t ∘ L) c, Ideal.map_sup, row_local]
    have sh : Jets.shorter (dehomLin t ∘ L) c = dehomLin t ∘ Jets.shorter L c := by
      funext i; simp [Function.comp_def, Jets.shorter]
    rw [sh,Ideal.map_span _ {((dehomLin t) ∘ L) 0},Set.image_singleton]
    rfl
  have cov := iSup_basicOpen_X_eq_top k 13
  have eqn := le_antisymm
    (Scheme.IdealSheafData.le_of_iSup_eq_top (cell k) cov fun t => (onCells t).le)
    (Scheme.IdealSheafData.le_of_iSup_eq_top (cell k) cov fun t => (onCells t).ge)
  simpa only [cut, sup_assoc] using congrArg (adjointIdeal k ⊔ ·) eqn

def regularRows (L : Fin n → Lin k) : Prop :=
  ∀ i : Fin 6, Jets.Full (evaluateRow i ∘ L)

variable (L : Fin n → Lin k) {Y : Scheme.{u}} (j : Y ⟶ Plane k) [IsClosedImmersion j]
    (ker : j.ker = cut L)

include ker in
theorem regularRows_of_smooth {d : ℕ} (count : d+n=5) (s : Smooth (j ≫ projToSpecCoeff k 13))
    (dim : topologicalKrullDim Y ≤ d) : regularRows L := by
  letI := s
  intro i
  exact Jets.full_of_affine_expected (j ≫ projToSpecCoeff k 13) _ _ (cutChart L j ker i)
    (cutChart_over L j ker i) (isAffineOpen_subschemeChart j (pivotIndex i))
    (((Nat.card_congr Equiv.ulift).trans (Nat.card_fin 5)).trans count.symm) dim

include ker in
theorem smooth_of_regularRows [IsAlgClosed k] (h : regularRows L) :
    SmoothOfRelativeDimension (5-n) (j ≫ projToSpecCoeff k 13) := by
  have adj : adjointIdeal k ≤ j.ker := by rw [ker, cut]; exact le_sup_left
  refine HasRingHomProperty.of_iSup_eq_top (P := @SmoothOfRelativeDimension (5-n))
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (5-n)))
    (fun i : Fin 6 => ⟨subschemeChart j (pivotIndex i), isAffineOpen_subschemeChart j (pivotIndex i)⟩)
    (pivot_cover j adj) fun i => ?_
  have sz : Nat.card Vars.{u} = 5 := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 5)
  exact sz ▸ Jets.locally_of_affine_full (j ≫ projToSpecCoeff k 13) _ _ (cutChart L j ker i)
    (cutChart_over L j ker i) (h i)

def stepIdeal {Z : Scheme.{u}} (i : Z ⟶ Plane k) (l : Lin k) :=
  (PanelG.RegularCut.equationIdeal l).comap i

inductive SmoothFlag {G : Scheme.{u}} (b : G ⟶ Plane k) (r : ℕ) :
    ∀ {Z : Scheme.{u}}, (Z ⟶ Plane k) → ℕ → Prop where
  | base : SmoothFlag b r b r
  | cut {Z : Scheme.{u}} {i : Z ⟶ Plane k} {d : ℕ} (prev : SmoothFlag b r i (d+1))
      (l : Lin k) (smooth : SmoothOfRelativeDimension d
        ((stepIdeal i l).subschemeι ≫ i ≫ projToSpecCoeff k 13)) :
      SmoothFlag b r ((stepIdeal i l).subschemeι ≫ i) d

theorem SmoothFlag.closed {G Z : Scheme.{u}} {b : G ⟶ Plane k} [IsClosedImmersion b]
    {i : Z ⟶ Plane k} {r d : ℕ} (h : SmoothFlag b r i d) : IsClosedImmersion i := by
  induction h with
  | base => infer_instance
  | cut _ _ _ ih =>
    letI := ih
    infer_instance

theorem SmoothFlag.smoothDim {G Z : Scheme.{u}} {b : G ⟶ Plane k} {i : Z ⟶ Plane k}
    {r d : ℕ} (h : SmoothFlag b r i d) (sm : SmoothOfRelativeDimension r (b ≫ projToSpecCoeff k 13)) :
    SmoothOfRelativeDimension d (i ≫ projToSpecCoeff k 13) := by
  cases h with
  | base => exact sm
  | cut _ _ s => rwa [Category.assoc]

theorem flag_of_regularRows [IsAlgClosed k] [CharZero k] {n : ℕ} (l : Fin n → Lin k)
    (h : regularRows l) (hn : n ≤ 5) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Plane k), IsClosedImmersion i ∧ i.ker = cut l ∧
      SmoothFlag (adjointIdeal k).subschemeι 5 i (5-n) := by
  induction n with
  | zero => exact ⟨_,_,inferInstance, by simp only [cut,iSup_of_empty,sup_bot_eq,
      Scheme.IdealSheafData.ker_subschemeι],.base⟩
  | succ n ih =>
    obtain ⟨c, good⟩ := Jets.simultaneous_shortening (fun _ : Fin 6 => Vars.{u}) evaluateRow l h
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
    have prev : SmoothFlag (adjointIdeal k).subschemeι 5 i ((5-(n+1))+1) :=
      (show 5-n = (5-(n+1))+1 by omega) ▸ hflag
    refine ⟨_,p,inferInstance,hp,.cut prev (l 0) ?_⟩
    simpa only [p, Category.assoc] using sm

include ker in
/-- The smooth flag is chosen over the original field. The last member has
the original section ideal, even when some supplied partial cuts are singular. -/
theorem supplied_flag [IsAlgClosed k] [CharZero k] {d : ℕ} (count : d+n=5)
    (sm : Smooth (j ≫ projToSpecCoeff k 13)) (dim : topologicalKrullDim Y ≤ d) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ Plane k), IsClosedImmersion i ∧ i.ker = cut L ∧
      SmoothFlag (adjointIdeal k).subschemeι 5 i d := by
  obtain ⟨Z,i,ci,hi,hf⟩ := flag_of_regularRows L (regularRows_of_smooth L j ker count sm dim) (by omega)
  exact ⟨Z,i,ci,hi,(show 5-n=d by omega) ▸ hf⟩

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
