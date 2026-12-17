import FanoThreefolds.NativeGenusTwelveConstructionEquations
import FanoThreefolds.NativeGenusTwelveConstructionReferenceCharts

open AlgebraicGeometry MvPolynomial
universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

theorem Normalized.map {M : Frame R} {c : Column} (h : Normalized M c) (φ : R →+* S) :
    Normalized (M.map φ) c := by
  intro i j
  rw [Matrix.map_apply,h i j]
  split <;> simp

theorem Normalized.self_minor {M : Frame R} {c : Column} (h : Normalized M c) :
    Grassmannian.plucker M c = 1 := by
  have e : M.submatrix id c = 1 := by
    ext i j
    exact (h i j).trans (Matrix.one_apply (i := i) (j := j)).symm
  rw [Grassmannian.plucker,e,Matrix.det_one]

theorem mapNet_net (φ : R →+* S) : mapNet φ (net R) = net S := funext (net_map φ)

theorem Conditions.map {M : Frame R} (h : Conditions M) (φ : R →+* S) :
    Conditions (M.map φ) := by
  apply (conditions_iff _).mpr
  intro i
  rw [← mapNet_net φ,← pairRows_map,(conditions_iff M).mp h,map_zero]

theorem homogeneous_frame (c : Column) :
    Normalized (universalFrame R c) c :=
  Grassmannian.chartMatrix_apply_self (k := 4) (n := 7) c X

/-- Over any test ring, killing the chart ideal is exactly imposing the nine
explicit equations on the normalized frame. -/
theorem frame_equations_iff (c : Column) (φ : Polys R c →+* S) :
    (∀ i, φ (equations (net R) c i) = 0) ↔ Conditions ((universalFrame R c).map φ) := by
  let e : Fin 9 ≃ Fin 3 × Fin 3 := (finProdFinEquiv (m := 3) (n := 3)).symm
  have eval (i : Fin 9) : φ (equations (net R) c i) =
      pairRows (net S) ((universalFrame R c).map φ) (e i) := by
    change φ (pairRows (mapNet C (net R)) (universalFrame R c) (e i)) = _
    rw [mapNet_net, pairRows_map, mapNet_net]
  rw [conditions_iff]
  constructor
  · intro h i
    obtain ⟨a,rfl⟩ := e.surjective i
    exact (eval a).symm.trans (h a)
  · intro h i
    exact (eval i).trans (h (e i))

variable (R)

abbrev frameIdeal (c : Column) := Ideal.span (Set.range (equations (net R) c))
abbrev FrameRing (c : Column) := Polys R c ⧸ frameIdeal R c
abbrev project (c : Column) := Ideal.Quotient.mk (frameIdeal R c)
abbrev coefficient (c : Column) : R →+* FrameRing R c := (project R c).comp C
def taut (c : Column) : Frame (FrameRing R c) := (universalFrame R c).map (project R c)

theorem taut_normalized (c : Column) : Normalized (taut R c) c :=
  (homogeneous_frame c).map (project R c)

theorem taut_conditions (c : Column) : Conditions (taut R c) :=
  (frame_equations_iff c (project R c)).mp fun i =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

theorem taut_entry (c : Column) (j : Fin 7) (hj : j ∉ Set.range c) (i : Fin 3) :
    taut R c i j = project R c (X (ULift.up (⟨j,hj⟩,i))) := by
  rw [taut, Matrix.map_apply, universalFrame,
    Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 7) c _ _ hj]

variable {R}

theorem frame_hom_ext (c : Column) {f g : FrameRing R c →+* S}
    (base : f.comp (coefficient R c) = g.comp (coefficient R c))
    (same : (taut R c).map f = (taut R c).map g) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro x
    exact DFunLike.congr_fun base x
  · rintro ⟨⟨⟨j,hj⟩,i⟩⟩
    have h := congrArg (fun M : Frame S => M i j) same
    simp only [Matrix.map_apply, taut_entry R c j hj] at h
    exact h

def evalFrame (c : Column) (φ : R →+* S) (M : Frame S) : Polys R c →+* S :=
  eval₂Hom φ (fun j : ChartVars.{u} c => M j.down.2 j.down.1.val)

theorem evalFrame_frame (c : Column) (φ : R →+* S) (M : Frame S) (pivot : Normalized M c) :
    (universalFrame R c).map (evalFrame c φ M) = M := by
  ext i j
  by_cases h : j ∈ Set.range c
  · obtain ⟨a,rfl⟩ := h
    exact ((homogeneous_frame c).map (evalFrame c φ M) i a).trans (pivot i a).symm
  · rw [Matrix.map_apply,universalFrame,
      Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 7) c _ _ h]
    exact eval₂Hom_X' _ _ _

/-- A normalized solution defines a map from the actual nine-equation algebra. -/
def liftFrame (c : Column) (φ : R →+* S) (M : Frame S) (pivot : Normalized M c)
    (cond : Conditions M) : FrameRing R c →+* S :=
  Ideal.Quotient.lift _ (evalFrame c φ M) (by
    have van := (frame_equations_iff c (evalFrame c φ M)).mpr
      ((evalFrame_frame c φ M pivot).symm ▸ cond)
    have sub : frameIdeal R c ≤ RingHom.ker (evalFrame c φ M) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact RingHom.mem_ker.mpr (van i)
    exact fun _ h => RingHom.mem_ker.mp (sub h))

theorem liftFrame_coefficient (c : Column) (φ : R →+* S) (M : Frame S) (pivot : Normalized M c)
    (cond : Conditions M) :
    (liftFrame c φ M pivot cond).comp (coefficient R c) = φ :=
  RingHom.ext fun a => eval₂Hom_C φ (fun j : ChartVars.{u} c => M j.down.2 j.down.1.val) a

theorem liftFrame_taut (c : Column) (φ : R →+* S) (M : Frame S) (pivot : Normalized M c)
    (cond : Conditions M) : (taut R c).map (liftFrame c φ M pivot cond) = M :=
  evalFrame_frame c φ M pivot

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
