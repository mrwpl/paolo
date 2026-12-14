import FanoThreefolds.NativeGenusTwelveConstructionChartRing
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u v

namespace FanoThreefolds.PanelE.GenusTwelve
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev AmbientPlane (R : Type u) [CommRing R] := AlgebraicGeometry.Proj (polyGrading R orderedDimension)
abbrev LinearForm (R : Type u) [CommRing R] := polyGrading R orderedDimension 1
variable {R : Type u} [CommRing R]

/-- The given linear contraction, with coefficients allowed to vary over a ring. -/
def familyContraction (B : Form R) (c : Fin 7) : LinearForm R :=
  ∑ q : Column, if q 0 < q 1 ∧ q 2 = c then
    B (q 0) (q 1) • (⟨X (position q), isHomogeneous_X R _⟩ : LinearForm R) else 0

def rowIdeal (l : LinearForm R) : (AmbientPlane R).IdealSheafData :=
  zeroScheme _ (twistingSheaf (polyGrading R orderedDimension) ((1 : ℕ) : ℤ))
    (degreeSection (polyGrading R orderedDimension) 1 l)

def familyRows (B : Net R) (i : Fin 3 × Fin 7) : LinearForm R :=
  familyContraction (B i.1) i.2

def familyIdeal (B : Net R) : (AmbientPlane R).IdealSheafData :=
  ambientIdeal R ⊔ ⨆ i, rowIdeal (familyRows B i)

/-- Specialization over a field recovers the frozen ideal, including the ambient summand. -/
theorem familyIdeal_eq {k : Type u} [Field k] (B : Net k) :
    familyIdeal B = sectionIdeal B := by
  rw [familyIdeal, ambientIdeal_eq, iSup_prod]
  rfl

def mapNet {S : Type v} [CommRing S] (φ : R →+* S) (B : Net R) : Net S :=
  fun i => (B i).map φ

def restrictRow (q : Column) (l : LinearForm R) : Polys R q :=
  substitution R q (dehomCoeff R (position q) l.val)

theorem restrictRow_contraction (B : Form R) (q : Column) (c : Fin 7) :
    restrictRow q (familyContraction B c) =
      contractedMinor (B.map C) (universalFrame R q) c := by
  have scalar (a : R) : dehomCoeff R (position q) (C a) = C a := by
    simp [dehomCoeff_eq_aeval]
  unfold restrictRow familyContraction contractedMinor
  rw [Submodule.coe_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : p 0 < p 1 ∧ p 2 = c
  · rw [if_pos h, if_pos h, Submodule.coe_smul, smul_eq_C_mul, map_mul, map_mul, scalar,
      substitution_C, substitution_dehom_X]
    rfl
  · simp only [if_neg h, Submodule.coe_zero, map_zero]

/-- The nine scalar chart equations in a fixed order. -/
def equations (B : Net R) (q : Column) : Fin 9 → Polys R q :=
  pairRows (mapNet C B) (universalFrame R q) ∘ (finProdFinEquiv (m := 3) (n := 3)).symm

theorem equations_span (B : Net R) (q : Column) :
    Ideal.span (Set.range (equations B q)) =
      Ideal.span (Set.range (fun i => restrictRow q (familyRows B i))) := by
  have reindex : Set.range (equations B q) =
      Set.range (pairRows (mapNet C B) (universalFrame R q)) := by
    unfold equations
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have h : (fun i => restrictRow q (familyRows B i)) =
      contractionRows (mapNet C B) (universalFrame R q) :=
    funext fun i => restrictRow_contraction (B i.1) q i.2
  rw [reindex,h]
  exact (chart_contractionRows_span_eq (mapNet C B) q X).symm

theorem rowPair_map {S : Type v} [CommRing S] (φ : R →+* S) (B : Form R)
    (M : Frame R) (a b : Fin 3) :
    φ (rowPair B M a b) = rowPair (B.map φ) (M.map φ) a b := by
  unfold rowPair
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : p.1 < p.2 <;> simp [h]

theorem pairRows_map {S : Type v} [CommRing S] (φ : R →+* S) (B : Net R)
    (M : Frame R) (i : Fin 3 × Fin 3) :
    φ (pairRows B M i) = pairRows (mapNet φ B) (M.map φ) i := by
  obtain ⟨t,j⟩ := i
  fin_cases j
  · exact rowPair_map φ (B t) M 0 1
  · exact rowPair_map φ (B t) M 0 2
  · exact rowPair_map φ (B t) M 1 2

/-- Coefficient change commutes with all nine equations, including over a pencil base. -/
theorem equations_map {S : Type u} [CommRing S] (φ : R →+* S) (B : Net R)
    (q : Column) (i : Fin 9) :
    MvPolynomial.map φ (equations B q i) = equations (mapNet φ B) q i := by
  let ψ := MvPolynomial.map (σ := ChartVars.{u} q) φ
  have hB : mapNet ψ (mapNet C B) = mapNet C (mapNet φ B) := by
    funext t a b
    exact MvPolynomial.map_C φ (B t a b)
  have hM : (universalFrame R q).map ψ = universalFrame S q := by
    unfold universalFrame
    rw [← Grassmannian.chartMatrix_map]
    exact congrArg (Grassmannian.chartMatrix (k := 4) (n := 7) q)
      (funext fun j => MvPolynomial.map_X φ j)
  let j : Fin 3 × Fin 3 := finProdFinEquiv.symm i
  change ψ (pairRows (mapNet C B) (universalFrame R q) j) =
    pairRows (mapNet C (mapNet φ B)) (universalFrame S q) j
  rw [pairRows_map,hB,hM]

end
end FanoThreefolds.PanelE.GenusTwelve
