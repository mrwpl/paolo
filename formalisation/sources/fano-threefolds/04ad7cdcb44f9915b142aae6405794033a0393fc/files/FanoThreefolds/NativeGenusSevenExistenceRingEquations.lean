import FanoThreefolds.NativeGenusSevenExistenceModel
import FanoThreefolds.ClaudeGenusEightExistenceUnit02
import Mathlib.Tactic.FinCases

/-! The actual zero schemes of the ten Cartan forms over a coefficient algebra.
The frozen field equations are transported through the degree-section
comparison for polynomial projective space. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.ProjectiveCohomology (projModelMap projModelTwistTransport)
open ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

/-- The frozen form ideal, over an arbitrary coefficient ring. -/
def ringFormIdeal (R : Type u) [CommRing R] (d : ℕ) (F : polyGrading R 15 d) :
    (AlgebraicGeometry.Proj (polyGrading R 15)).IdealSheafData :=
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading R 15) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 15) (d : ℤ)
  zeroScheme _ (twistingSheaf (polyGrading R 15) (d : ℤ)) (degreeSection (polyGrading R 15) d F)

theorem ringFormIdeal_field (k : Type u) [Field k] (d : ℕ) (F : polyGrading k 15 d) :
    ringFormIdeal k d F = PanelG.RegularCut.equationIdeal F := rfl

/-- Coefficient change of a homogeneous form. -/
def mapSpinorForm {R S : Type u} [CommRing R] [CommRing S] (h : R →+* S) {d : ℕ}
    (q : polyGrading R 15 d) : polyGrading S 15 d :=
  ⟨MvPolynomial.map h q.val, (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (((MvPolynomial.mem_homogeneousSubmodule _ _).1 q.property).map h)⟩

private theorem ringLine (R : Type u) [CommRing R] (d : ℤ) :
    Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading R 15))
      (twistingSheaf (polyGrading R 15) d) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading R 15) d
attribute [local instance] ringLine

/-- Scheme-theoretic vanishing of a form commutes with coefficient change. -/
theorem comap_ringFormIdeal {R T : Type u} [CommRing R] [CommRing T] (h : R →+* T) {d : ℕ}
    (a : polyGrading R 15 d) (b : polyGrading T 15 d) (eqn : MvPolynomial.map h a.val = b.val) :
    (ringFormIdeal R d a).comap (projModelMap 15 h) = ringFormIdeal T d b := by
  let f := projModelMap 15 h
  let L : (AlgebraicGeometry.Proj (polyGrading R 15)).Modules := twistingSheaf (polyGrading R 15) (d : ℤ)
  let T' : (AlgebraicGeometry.Proj (polyGrading T 15)).Modules := twistingSheaf (polyGrading T 15) (d : ℤ)
  let e : (Scheme.Modules.pullback f).obj L ≅ T' := projModelTwistTransport 15 h d
  let z := degreeSection (polyGrading R 15) d a
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading T 15))
      ((Scheme.Modules.pullback f).obj L) :=
    isInvertible_pullbackObj f L
  have transport : e.hom.app ⊤ (pullbackGlobalSections f L z) = degreeSection (polyGrading T 15) d b := by
    refine (congrArg (fun w : Γ((Scheme.Modules.pullback f).obj L,⊤) => e.hom.app ⊤ w)
      (pullbackGlobalSections_eq_pullbackSectionTop f L z)).trans ?_
    exact (Stacks.ProjectiveCohomology.projModelTwistTransport_app_top_degreeSection 15 h d a).trans
      (congrArg (degreeSection (polyGrading T 15) d) (Subtype.ext eqn))
  exact (Stacks.Divisors.zeroScheme_pullback f L z).symm.trans
    ((Stacks.Divisors.zeroScheme_congr_iso e (pullbackGlobalSections f L z)).symm.trans
      (congrArg (fun w : Γ(T', ⊤) => zeroScheme (AlgebraicGeometry.Proj (polyGrading T 15)) T' w)
        transport))

/-- The frozen integer-coefficient Cartan equations agree over any two fields. -/
theorem map_cartan {k K : Type u} [Field k] [Field K] (h : k →+* K) (i : Fin 10) :
    MvPolynomial.map h (cartanQuadrics k i).val = (cartanQuadrics K i).val := by
  fin_cases i <;> simp [cartanQuadrics, quadraticMonomial]

/-- The ten equations over a coefficient algebra, before imposing any hyperplanes. -/
def spinorOver {k R : Type u} [Field k] [CommRing R] (h : k →+* R) :
    (AlgebraicGeometry.Proj (polyGrading R 15)).IdealSheafData :=
  ⨆ i : Fin 10, ringFormIdeal R 2 (mapSpinorForm h (cartanQuadrics k i))

theorem spinorOver_field {k K : Type u} [Field k] [Field K] (h : k →+* K) :
    spinorOver h = spinorIdeal K := by
  unfold spinorOver spinorIdeal
  apply congrArg iSup
  funext i
  have e : mapSpinorForm h (cartanQuadrics k i) = cartanQuadrics K i := Subtype.ext (map_cartan h i)
  exact (congrArg (ringFormIdeal K 2) e).trans (ringFormIdeal_field K 2 _)

theorem spinorOver_comap {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    (ρ : k →+* R) (h : R →+* S) :
    (spinorOver ρ).comap (projModelMap 15 h) = spinorOver (h.comp ρ) := by
  simp only [spinorOver, Claude20261209.GenusEight.Ring.comap_iSup]
  apply congrArg iSup
  funext i
  apply comap_ringFormIdeal
  change MvPolynomial.map h (MvPolynomial.map ρ (cartanQuadrics k i).val) =
    MvPolynomial.map (h.comp ρ) (cartanQuadrics k i).val
  rw [MvPolynomial.map_map]

end
end FanoThreefolds.PanelE.GenusSeven.Existence
