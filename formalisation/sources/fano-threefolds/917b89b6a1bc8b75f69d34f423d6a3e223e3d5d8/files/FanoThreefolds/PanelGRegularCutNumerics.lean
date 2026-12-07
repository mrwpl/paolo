import FanoThreefolds.QuadricsNumericsPolynomial
import FanoThreefolds.CubicDegree
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic
import Mathlib.RingTheory.Polynomial.HilbertPoly
import FanoThreefolds.PanelGRegularCutAdjunction
import FanoThreefolds.PanelGIntersectionRestriction
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf isCoherent_twistingSheaf_polyGrading)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelG.RegularCut

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

private theorem polynomialProj_positiveTwistEuler (k : Type u) [Field k] (N a : ℕ) :
    @eulerCharacteristic k _ _ (projToSpecCoeff k N) inferInstance
      (twistingSheaf (polyGrading k N) (a : ℤ)) (isCoherent_twistingSheaf_polyGrading k N a) =
        ((a + N).choose N : ℕ) := by
  let p := projToSpecCoeff k N
  let L : (AlgebraicGeometry.Proj (polyGrading k N)).Modules := twistingSheaf (polyGrading k N) (a : ℤ)
  letI hL : L.IsCoherent := isCoherent_twistingSheaf_polyGrading k N a
  have cmp (q : ℕ) : Module.finrank k (cohomologyOverField k p L q) =
      Module.finrank k (twistCohomology k N (a : ℤ) q) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k N L q).toLinearEquiv.finrank_eq
  have van (q : ℕ) (hq : q ≠ 0) : Module.finrank k (twistCohomology k N (a : ℤ) q) = 0 := by
    have hz : Limits.IsZero (twistCohomology k N (a : ℤ) q) := by
      by_cases h : q = N
      · subst q
        cases N with
        | zero => exact (hq rfl).elim
        | succ n => exact isZero_twistCohomology_top_of_lt k n (by omega)
      · exact isZero_twistCohomology k N (a : ℤ) q (by omega)
    letI := ModuleCat.subsingleton_of_isZero hz
    exact Module.finrank_zero_of_subsingleton
  change @eulerCharacteristic k _ _ p _ L hL = _
  rw [eulerCharacteristic_eq_finsum]
  simp only [cmp]
  rw [finsum_eq_single _ 0 (fun q hq => by simp [van q hq]), pow_zero, one_mul,
    (twistCohomologyIsoHomogeneous k N (a : ℤ) (by omega)).toLinearEquiv.finrank_eq,
    MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
  norm_cast
  convert (Nat.choose_symm_add (a := a) (b := N)) using 2 <;> omega

theorem polynomialProj_dimension (k : Type u) [Field k] (N : ℕ) :
    topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k N)) = (N : WithBot ℕ∞) := by
  simpa only [Nat.add_sub_cancel] using
    (Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := N + 1) (by omega))

/-- The top intersection of the actual Serre hyperplane bundle on polynomial projective
space over any field, including projective dimension zero. -/
theorem polynomialProj_hyperplaneDegree (k : Type u) [Field k] (N : ℕ) :
    let T : (AlgebraicGeometry.Proj (polyGrading k N)).Modules := twistingSheaf (polyGrading k N) (1 : ℤ)
    letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k N)) T :=
      Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
        (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k N) 1
    selfIntersectionNumber k (projToSpecCoeff k N) (𝟙 _) N (polynomialProj_dimension k N).le T = 1 := by
  intro T
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k N)) T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k N) 1
  let X := AlgebraicGeometry.Proj (polyGrading k N)
  let s := projToSpecCoeff k N
  obtain ⟨P, _, values, top⟩ := tensorEulerPolynomialWithDegree s N (polynomialProj_dimension k N) T
  have sample (a : ℕ) : P.eval (a : ℚ) = (((a + N).choose N : ℕ) : ℚ) := by
    let L : X.Modules := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 T (a : ℤ)
    let S : X.Modules := twistingSheaf (polyGrading k N) (a : ℤ)
    letI hL : L.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s L
    letI hS : S.IsCoherent := isCoherent_twistingSheaf_polyGrading k N a
    let e : L ≅ S := Stacks.PowerFamilyBridge.tensorPowerModuleIso X T a ≪≫
      Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf (polyGrading k N)
        (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k) a
    have h := (values (a : ℤ)).trans (congrArg (fun z : ℤ => (z : ℚ))
      ((@eulerCharacteristic_eq_of_iso k _ X s _ L S hL hS e).trans
        (polynomialProj_positiveTwistEuler k N a)))
    exact_mod_cast h
  have polynomial : P = Polynomial.preHilbertPoly ℚ N 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨a,rfl⟩
    exact (sample a).trans (by simpa only [Nat.sub_zero] using
      (Polynomial.preHilbertPoly_eq_choose_add_sub ℚ N (k := 0) (n := a) (Nat.zero_le _)).symm)
  rw [polynomial, Polynomial.coeff_preHilbertPoly_self,
    mul_inv_cancel₀ (show (N.factorial : ℚ) ≠ 0 by positivity)] at top
  exact_mod_cast top

end FanoThreefolds.PanelG.RegularCut
end

section
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u
namespace FanoThreefolds.PanelG.RegularCut

attribute [local instance] MvPolynomial.gradedAlgebra cutTwistInvertible cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- For a degree-a Cartier equation on any closed subscheme of projective space, the
hyperplane degree of its zero scheme is a times the preceding hyperplane degree. -/
theorem projectiveRegularCut_degree_step {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j]
    (f : Form k N) (reg : IsRegularSection _ _ (cutSection j f))
    (n : ℕ) (hd : topologicalKrullDim X ≤ (n+1 : ℕ)) :
    ∃ hD : topologicalKrullDim (cutIdeal j f).subscheme ≤ n,
      intersectionNumber k (projToSpecCoeff k N) ((cutIdeal j f).subschemeι ≫ j) n hD
          (fun _ => twistingSheaf (polyGrading k N) 1) =
        (f.1 : ℤ) * intersectionNumber k (projToSpecCoeff k N) j (n+1) hd
          (fun _ => twistingSheaf (polyGrading k N) 1) := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k N)
  let p := projToSpecCoeff k N
  let T (a : ℤ) : P.Modules := twistingSheaf (polyGrading k N) a
  let H := T 1
  let base : Fin (n+1) → P.Modules := fun _ => H
  let pow := tensorPower P.presheaf P.ringCatSheaf.2 H (f.1 : ℤ)
  let raw := Function.update base 0 pow
  let L := Function.update base 0 (T (f.1 : ℤ))
  letI rawInv (i : Fin (n+1)) : Stacks.Ample.IsInvertibleModule P (raw i) :=
    isInvertible_update base 0 pow i
  letI twInv (i : Fin (n+1)) : Stacks.Ample.IsInvertibleModule P (L i) :=
    isInvertible_update base 0 (T (f.1 : ℤ)) i
  let e : pow ≅ T (f.1 : ℤ) := Stacks.PowerFamilyBridge.tensorPowerModuleIso P H f.1 ≪≫
    Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf (polyGrading k N)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (N+1)) k) f.1
  have cmp := intersectionNumber_eq_of_iso_at k p j (n+1) hd raw L 0
    (fun q hq => (Function.update_of_ne hq _ _).trans (Function.update_of_ne hq _ _).symm)
    (eqToIso (Function.update_self 0 _ base) ≪≫ e ≪≫ (eqToIso (Function.update_self 0 _ base)).symm)
  have scaled := intersectionNumber_update_tensorPower k p j (n+1) hd base 0 f.1
  let D := cutIdeal j f
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X (cutTwist j f.1) (cutSection j f)).2 reg
  have hD := topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k p j n hd D
  let line : (Scheme.Modules.pullback j).obj (L 0) ≅ (Stacks.Divisors.invertibleSheaf D : X.Modules) :=
    (Scheme.Modules.pullback j).mapIso (eqToIso (Function.update_self 0 _ base)) ≪≫
      invertibleSheafIsoZeroSchemeOfIsRegularSection (cutTwist j f.1) (cutSection j f) reg
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k p j n hd L D hD line
  have tail : (fun i : Fin n => L i.succ) = fun _ => H :=
    funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
  have eqn := (intersectionNumber_congr_family k p (D.subschemeι ≫ j) n hD tail).symm.trans
    (cut.symm.trans (cmp.symm.trans scaled))
  exact ⟨hD,eqn⟩

/-- Repeated Cartier cuts multiply the hyperplane degree, also when intermediate schemes
are singular and when the source has been replaced by an isomorphic presentation over Proj. -/
theorem CutTower.hyperplaneDegree {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}}
    {j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)} {ls : List (Form k N)}
    (tower : CutTower k N j ls) : ∀ e : ℕ, ls.length + e = N →
      ∀ [IsClosedImmersion j], ∃ h : topologicalKrullDim X ≤ e,
        intersectionNumber k (projToSpecCoeff k N) j e h (fun _ => twistingSheaf (polyGrading k N) 1) =
          (ls.map fun f => (f.1 : ℤ)).prod := by
  induction tower with
  | nil =>
    intro e dim _
    have eqn : e = N := by simpa using dim
    subst e
    exact ⟨(polynomialProj_dimension k N).le, polynomialProj_hyperplaneDegree k N⟩
  | @snoc X j xs prev f reg ih =>
    intro e dim _
    letI := prev.closedImmersion
    have d : xs.length + (e+1) = N := by simpa [Nat.add_assoc, Nat.add_comm 1 e] using dim
    obtain ⟨h,deg⟩ := ih (e+1) d
    obtain ⟨hd,step⟩ := projectiveRegularCut_degree_step j f reg e h
    exact ⟨hd, by rw [step,deg]; simp [mul_comm]⟩
  | @overIso X Y j b xs prev iso triangle ih =>
    intro e dim _
    letI := prev.closedImmersion
    obtain ⟨h,deg⟩ := ih e dim
    have h' : topologicalKrullDim Y ≤ e :=
      (IsHomeomorph.topologicalKrullDim_eq iso.hom iso.hom.homeomorph.isHomeomorph).le.trans h
    exact ⟨h', (intersectionNumber_of_iso_over (projToSpecCoeff k N) j iso b triangle e h h'
      (fun _ => twistingSheaf (polyGrading k N) 1)).trans deg⟩

/-- Bézout degree on the supplied scheme of a homogeneous complete intersection over k. -/
theorem projectiveCompleteIntersectionDegree {k : Type u} [Field k] {N c : ℕ}
    (d : Fin c → ℕ) (F : ∀ i, polyGrading k N (d i)) {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)) [IsClosedImmersion j] (e : ℕ)
    (dim : c + e = N)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k)
      (List.ofFn fun i => (F i : MvPolynomial (Fin (N+1)) k)))
    (ker : j.ker = ⨆ i, equationIdeal (F i)) :
    ∃ hd : topologicalKrullDim X ≤ e,
      selfIntersectionNumber k (j ≫ projToSpecCoeff k N) (𝟙 X) e hd (cutTwist j 1) =
        ∏ i, (d i : ℤ) := by
  let ls := formList d F
  have len : ls.length + e = N := by simpa [ls, formList] using dim
  obtain ⟨hd,deg⟩ := (projectiveCutTower d F j reg ker).hyperplaneDegree e len
  have transport := intersectionNumber_restricted_source (projToSpecCoeff k N) j e hd
    (fun _ => twistingSheaf (polyGrading k N) 1)
  refine ⟨hd, transport.symm.trans (deg.trans ?_)⟩
  simp [formList,List.map_ofFn,List.prod_ofFn]

end FanoThreefolds.PanelG.RegularCut
end
