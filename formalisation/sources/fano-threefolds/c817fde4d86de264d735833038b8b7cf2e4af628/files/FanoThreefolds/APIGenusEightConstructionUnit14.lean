import FanoThreefolds.APIGenusEightConstructionUnit13
import FanoThreefolds.PanelEPointProjAtlasTransitions

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
set_option Elab.async false

noncomputable abbrev emb (k : Type u) [Field k] := (grassmannIdeal k).subschemeι
noncomputable abbrev cell (k : Type u) [Field k] (t : Fin 15) := subschemeChart (emb k) t

/-- State the presentation with the frozen ideal in its codomain once, so that
later coordinate computations need not unfold the fifteen quadrics. -/
noncomputable def frozenChart (k : Type u) [Field k] (t : Fin 15) :
    MvPolynomial (Vars.{u} t) k ≃+* Γ((grassmannIdeal k).subscheme,cell k t) := ambientChartEquiv k t
set_option maxHeartbeats 1000000 in
theorem frozenChart_apply (k : Type u) [Field k] (t : Fin 15) (p : MvPolynomial (Fin 14) k) :
    frozenChart k t (minorSubst k t p) = chartPresentation (emb k) t p := ambientChartEquiv_apply k t p

def side (b : Bool) : Fin 15 := if b then 1 else 0
def freeCol (b : Bool) : Fin 8 → Fin 6 := if b then ![1,3,4,5,1,3,4,5] else ![2,3,4,5,2,3,4,5]
def freeRow : Fin 8 → Fin 2 := ![1,1,1,1,0,0,0,0]

theorem free_not_pivot : ∀ b i, freeCol b i ∉ Set.range (plus (side b)) := by
  intro b i ⟨v,h⟩
  have ne : ∀ b i v, plus (side b) v ≠ freeCol b i := by decide
  exact ne b i v h

def freeIndex (b : Bool) (i : Fin 8) : Vars.{u} (side b) := ⟨⟨freeCol b i,free_not_pivot b i⟩,freeRow i⟩

noncomputable def orderedVars (b : Bool) : Fin 8 ≃ Vars.{u} (side b) := Equiv.ofBijective (freeIndex b) (by
  constructor
  · intro i j h
    have inj : ∀ b, Function.Injective (fun i => (freeCol b i,freeRow i)) := by decide
    exact inj b (congrArg (fun v : Vars (side b) => (v.down.1.val, v.down.2)) h)
  · rintro ⟨⟨⟨c,hc⟩,r⟩⟩
    have sur : ∀ b c r, (∀ v, plus (side b) v ≠ c) → ∃ i, freeCol b i = c ∧ freeRow i = r := by decide
    obtain ⟨i,hi,hr⟩ := sur b c r (fun v hv => hc ⟨v,hv⟩)
    exact ⟨i,congrArg ULift.up (Prod.ext (Subtype.ext hi) hr)⟩)

noncomputable def cellPoly (k : Type u) [Field k] (b : Bool) : MvPolynomial (Fin 8) k ≃+* Γ((grassmannIdeal k).subscheme,cell k (side b)) :=
  (renameEquiv k (orderedVars b)).toRingEquiv.trans (frozenChart k (side b))

noncomputable def constantMap {k : Type u} [Field k] (U : (grassmannIdeal k).subscheme.Opens) :=
  ((ambientBase k).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

theorem cellPoly_C {k : Type u} [Field k] (b : Bool) (v : k) : cellPoly k b (C v) = constantMap (cell k (side b)) v := by
  change frozenChart k (side b) ((renameEquiv k (orderedVars b)) (algebraMap k _ v)) = _
  rw [AlgEquiv.commutes,← (minorSubst k (side b)).commutes,frozenChart_apply]
  exact chartPresentation_C (emb k) (side b) v

noncomputable abbrev localCoords (k : Type u) [Field k] (b : Bool) (i : Fin 8) := cellPoly k b (X i)

noncomputable def cellBaseAlgEquiv (k : Type u) [Field k] (b : Bool) :
    letI := ((ambientBase k).appLE ⊤ (cell k (side b)) le_top).hom.toAlgebra
    MvPolynomial (Fin 8) Γ(Spec (.of k),⊤) ≃ₐ[Γ(Spec (.of k),⊤)] Γ((grassmannIdeal k).subscheme,cell k (side b)) := by
  letI := ((ambientBase k).appLE ⊤ (cell k (side b)) le_top).hom.toAlgebra
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine AlgEquiv.ofRingEquiv (f := (MvPolynomial.mapEquiv (Fin 8) e).trans (cellPoly k b)) ?_
  intro a; change cellPoly k b (MvPolynomial.map e.toRingHom (C a)) = _
  rw [map_C,cellPoly_C]; change ((ambientBase k).appLE ⊤ _ le_top).hom (e.symm (e a)) = _; rw [e.symm_apply_apply]; rfl

noncomputable abbrev volume (k : Type u) [Field k] (b : Bool) := topForm (ambientBase k) (localCoords k b)

theorem volume_generator {k : Type u} [Field k] (b : Bool) : Function.Bijective fun a : Γ((grassmannIdeal k).subscheme,cell k (side b)) => a • volume k b := by
  letI := ((ambientBase k).appLE ⊤ (cell k (side b)) le_top).hom.toAlgebra
  let e := cellBaseAlgEquiv k b
  have h := topForm_generates (ambientBase k) (isAffineOpen_subschemeChart (emb k) (side b)) (isAffineOpen_top (Spec (.of k))) le_top e.symm
  have hx (i : Fin 8) : e (X i) = localCoords k b i := by change cellPoly k b (MvPolynomial.map _ (X i)) = _; rw [map_X]
  simpa only [AlgEquiv.symm_symm,hx,volume] using h

/-- Reconstruct the normalized matrix from its minors when the specified two columns are the identity. -/
theorem recover_universal (k : Type u) [Field k] (t : Fin 15) : normalizedMatrix (matrixMinors (universal k t)) t = universal k t := by
  let M := universal k t
  have self (a v : Fin 2) : M a (plus t v) = if a = v then 1 else 0 := Grassmannian.chartMatrix_apply_self (k := 4) (n := 6) _ (X : Vars t → MvPolynomial (Vars t) k) a v
  funext a c
  fin_cases a
  · change entries (matrixMinors M) c (plus t 1) = M 0 c
    simp [entries_minors,minor,self]
  · change entries (matrixMinors M) (plus t 0) c = M 1 c
    simp [entries_minors,minor,self]

theorem cellPoly_minor {k : Type u} [Field k] (t i : Fin 15) : frozenChart k t (matrixMinors (universal k t) i) = coordRatio (emb k) t i := by
  rw [← subst_dehom_X,frozenChart_apply]; rfl

theorem map_entries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : Fin 15 → R) (a b : Fin 6) :
    f (entries p a b) = entries (fun i => f (p i)) a b := by unfold entries; split <;> first | rfl | split <;> simp

theorem localCoords_read {k : Type u} [Field k] (b : Bool) (i : Fin 8) :
    localCoords k b i = normalizedMatrix (coordRatio (emb k) (side b)) (side b) (freeRow i) (freeCol b i) := by
  let t := side b
  let e := frozenChart k t
  let M := universal k t
  have eqX : localCoords k b i = e (X (freeIndex b i)) := congrArg e (rename_X (orderedVars b) i)
  have hf : M (freeRow i) (freeCol b i) = X (freeIndex b i) := Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 6) (plus t) (X : Vars t → MvPolynomial (Vars t) k) _ (free_not_pivot b i)
  rw [eqX,← hf,← show normalizedMatrix (matrixMinors M) t = M from recover_universal k t]
  have hp : (fun v => e (matrixMinors M v)) = coordRatio (emb k) t := funext (cellPoly_minor t)
  generalize freeRow i = r; fin_cases r
  · exact (map_entries e.toRingHom (matrixMinors M) _ _).trans (congrArg (fun p => entries p (freeCol b i) (pairs t).val.2) hp)
  · exact (map_entries e.toRingHom (matrixMinors M) _ _).trans (congrArg (fun p => entries p (pairs t).val.1 (freeCol b i)) hp)

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
