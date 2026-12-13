import FanoThreefolds.NativeGenusNineConstructionSliceEquations
import FanoThreefolds.NativeGenusNineConstructionSliceEtale
import Mathlib.RingTheory.MvPolynomial.Basic

open MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusNine.TestSlice
noncomputable section

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S]
theorem map_bigCuts (φ : R →+* S) (v : Fin 6 → R) (i : Fin 6) :
    φ (bigCuts v i) = bigCuts (φ ∘ v) i := by
  have two : φ (2 : R) = 2 := map_natCast φ 2
  fin_cases i <;> simp [bigCuts, symmetricDet, two]

def chartIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 6) k) :=
  Ideal.span (Set.range (bigCuts (X : Fin 6 → MvPolynomial (Fin 6) k)))
abbrev ChartAlgebra (k : Type u) [Field k] := MvPolynomial (Fin 6) k ⧸ chartIdeal k
abbrev coeff (k : Type u) [Field k] : k →+* ChartAlgebra k := (Ideal.Quotient.mk _).comp C
def variableAt (k : Type u) [Field k] (i : Fin 6) : ChartAlgebra k := Ideal.Quotient.mk _ (X i)

theorem variable_cuts (k : Type u) [Field k] (i : Fin 6) : bigCuts (variableAt k) i = 0 :=
  (map_bigCuts (Ideal.Quotient.mk (chartIdeal k)) X i).symm.trans <|
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

def liftVector (κ : k →+* R) (v : Fin 6 → R) (hv : ∀ i, bigCuts v i = 0) :
    ChartAlgebra k →+* R := by
  have kill : chartIdeal k ≤ RingHom.ker (eval₂Hom κ v) := by
    unfold chartIdeal
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := map_bigCuts (eval₂Hom κ v) (X (R := k)) i
    change eval₂Hom κ v _ = 0
    simpa only [Function.comp_def, eval₂Hom_X', hv] using h
  exact Ideal.Quotient.lift (chartIdeal k) (eval₂Hom κ v)
    (fun _ h => RingHom.mem_ker.mp (kill h))

theorem liftVector_coeff (κ : k →+* R) (v : Fin 6 → R) (hv) :
    (liftVector κ v hv).comp (coeff k) = κ := by
  ext x
  simp [liftVector,coeff]

theorem liftVector_variable (κ : k →+* R) (v : Fin 6 → R) (hv) (i : Fin 6) :
    liftVector κ v hv (variableAt k i) = v i := by simp [liftVector,variableAt]

theorem chart_hom_ext {f g : ChartAlgebra k →+* R} (c : f.comp (coeff k) = g.comp (coeff k))
    (x : ∀ i, f (variableAt k i) = g (variableAt k i)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun c a
  · exact x

variable [CharZero k]
private def oneHalf (κ : k →+* R) := κ (2:k)⁻¹
private theorem half_two (κ : k →+* R) : oneHalf κ*2=1 := by
  simpa only [oneHalf,map_mul,map_ofNat,map_one] using congrArg κ (inv_mul_cancel₀ (by norm_num : (2:k) ≠ 0))

private def coordinatesOnSlice (κ : k →+* R) (f : ChartAlgebra k →+* R) : Parameters R :=
  parameters (fromCuts (oneHalf κ) (half_two κ) (f ∘ variableAt k)
    (fun i => (map_bigCuts f _ i).symm.trans (by rw [variable_cuts,map_zero])))

private theorem coordinates_ext (κ : k →+* R) {f g : ChartAlgebra k →+* R}
    (c : f.comp (coeff k) = g.comp (coeff k)) (same : coordinatesOnSlice κ f = coordinatesOnSlice κ g) :
    f = g := by
  apply chart_hom_ext c
  intro i
  have fg := congrArg (fun p : Parameters R => chartEntries (chart p)) same
  simp only [coordinatesOnSlice, chart_parameters, entries_fromCuts] at fg
  exact congrFun fg i

private def graphEvaluation (κ : k →+* R) (p : Parameters R) : ChartAlgebra k →+* R :=
  liftVector κ (chartEntries (chart p)) (entries_cut _)

private theorem coordinates_evaluation (κ : k →+* R) (p : Parameters R) :
    coordinatesOnSlice κ (graphEvaluation κ p) = p := by
  let eval := graphEvaluation κ p
  have vars : eval ∘ variableAt k = chartEntries (chart p) := funext (liftVector_variable _ _ _)
  unfold coordinatesOnSlice
  refine (congrArg parameters ?_).trans (parameters_chart p)
  apply (chartPresentationEquiv (oneHalf κ) (half_two κ)).symm.injective
  apply Subtype.ext
  exact (entries_fromCuts _ _ _ _).trans vars

private theorem param_ext {a b : Parameters R} (y : a.y = b.y) (e : a.e = b.e)
    (f : a.f = b.f) : a = b := by
  cases a; cases b; cases y; cases e; cases f; rfl

private def mapParameters (g : R →+* S) (p : Parameters R) : Parameters S where
  y := g p.y
  e := g p.e
  f := g p.f
  quartic := by simpa only [map_add, map_pow, map_one] using congrArg g p.quartic
  e_sq := by simpa only [map_pow, map_one] using congrArg g p.e_sq
  f_sq := by simpa only [map_pow, map_one] using congrArg g p.f_sq

private theorem coordinates_comp (κ : k →+* R) (baseS : k →+* S)
    (f : ChartAlgebra k →+* R) (g : R →+* S) :
    coordinatesOnSlice baseS (g.comp f) = mapParameters g (coordinatesOnSlice κ f) :=
  param_ext rfl (g.map_mul _ _).symm (g.map_mul _ _).symm

variable (k)
private def identityParameters : Parameters (ChartAlgebra k) :=
  coordinatesOnSlice (coeff k) (RingHom.id (ChartAlgebra k))
private def toSlice : ChartAlgebra k →+* SliceAlgebra k :=
  graphEvaluation (coefficientHom k) (universalParameters k)
private def fromSlice : SliceAlgebra k →+* ChartAlgebra k :=
  evaluation (coeff k) (identityParameters k)

private theorem toSlice_coeff : (toSlice k).comp (coeff k) = coefficientHom k :=
  liftVector_coeff (coefficientHom k) (chartEntries (chart (universalParameters k))) (entries_cut _)
private theorem fromSlice_coeff : (fromSlice k).comp (coefficientHom k) = coeff k :=
  (evaluation_on_coordinates (coeff k) (identityParameters k)).1
private theorem toSlice_coordinates :
    coordinatesOnSlice (coefficientHom k) (toSlice k) = universalParameters k :=
  coordinates_evaluation _ _
private theorem toSlice_parameters :
    mapParameters (toSlice k) (identityParameters k) = universalParameters k := by
  have h := coordinates_comp (coeff k) (coefficientHom k)
    (RingHom.id (ChartAlgebra k)) (toSlice k)
  rw [RingHom.comp_id] at h
  exact h.symm.trans (toSlice_coordinates k)
private theorem fromSlice_parameters :
    mapParameters (fromSlice k) (universalParameters k) = identityParameters k := by
  obtain ⟨_, y, e, f⟩ := evaluation_on_coordinates (coeff k) (identityParameters k)
  exact param_ext y e f

private theorem to_from : (toSlice k).comp (fromSlice k) = RingHom.id (SliceAlgebra k) := by
  obtain ⟨_, y, e, f⟩ := evaluation_on_coordinates (coeff k) (identityParameters k)
  have image := toSlice_parameters k
  have scalars : ((toSlice k).comp (fromSlice k)).comp (coefficientHom k) = coefficientHom k := by
    rw [RingHom.comp_assoc, fromSlice_coeff, toSlice_coeff]
  have lhs := evaluation_unique (coefficientHom k) (universalParameters k) ((toSlice k).comp (fromSlice k))
    scalars ((congrArg (toSlice k) y).trans (congrArg Parameters.y image))
    ((congrArg (toSlice k) e).trans (congrArg Parameters.e image))
    ((congrArg (toSlice k) f).trans (congrArg Parameters.f image))
  have rhs := evaluation_unique (coefficientHom k) (universalParameters k) (RingHom.id (SliceAlgebra k))
    (RingHom.id_comp _) rfl rfl rfl
  exact lhs.trans rhs.symm

private theorem from_to : (fromSlice k).comp (toSlice k) = RingHom.id (ChartAlgebra k) := by
  apply coordinates_ext (coeff k)
  · rw [RingHom.comp_assoc, toSlice_coeff, fromSlice_coeff, RingHom.id_comp]
  · exact (coordinates_comp (coefficientHom k) (coeff k) (toSlice k) (fromSlice k)).trans
      ((congrArg (mapParameters (fromSlice k)) (toSlice_coordinates k)).trans (fromSlice_parameters k))

/-- An actual equivalence of the two coefficient algebras, preserving the
original ground-field inclusion. -/
def sliceComparison : ChartAlgebra k ≃+* SliceAlgebra k :=
  RingEquiv.ofRingHom (toSlice k) (fromSlice k) (to_from k) (from_to k)

theorem sliceComparison_coeff (a : k) :
    sliceComparison k (coeff k a) = coefficientHom k a :=
  DFunLike.congr_fun (toSlice_coeff k) a

end
end FanoThreefolds.PanelE.GenusNine.TestSlice
