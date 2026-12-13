import FanoThreefolds.APIGenusEightConstructionUnit10
import FanoThreefolds.PanelBGrassmannianBundles

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev ambientBase (k : Type u) [Field k] := (grassmannIdeal k).subschemeι ≫ projToSpecCoeff k 14

theorem ambient_smoothDim (k : Type u) [Field k] : SmoothOfRelativeDimension 8 (ambientBase k) := by
  let g := (Grassmannian.schemeOver.over 4 6 (Spec (.of k))).hom
  letI : SmoothOfRelativeDimension 8 g := Grassmannian.smoothOfRelativeDimension_schemeOver 4 6 _
  change SmoothOfRelativeDimension 8 ((grassmannIdeal k).subschemeι ≫ projToSpecCoeff k 14)
  rw [← modelIso_over]; exact smoothOfRelativeDimension_comp (n := 0) (m := 8) (modelIso k).hom g

theorem ambient_integral (k : Type u) [Field k] [CharZero k] : IsIntegral (grassmannIdeal k).subscheme := by
  obtain ⟨x,hx⟩ := ambient_all_pivots (k := k)
  exact FanoThreefolds.PanelB.Plucker.integral_of_common_charts _ (iSup_subschemeChart_eq_top _) (ambient_chart_isIntegral k) x hx

theorem ambient_dimension (k : Type u) [Field k] [CharZero k] : topologicalKrullDim (grassmannIdeal k).subscheme = 8 := by
  letI := ambient_integral k
  letI := ambient_smoothDim k
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 8 (ambientBase k)

theorem boundary_integral (k : Type u) [Field k] [CharZero k] : IsIntegral (boundary k).subscheme := by
  let j := (boundary k).subschemeι
  let V (t : {a : Fin 15 // a ≠ 0}) := subschemeChart j t.val
  have C : IsOpenCover V := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨t,ht⟩ := (show IsOpenCover (subschemeChart j) from iSup_subschemeChart_eq_top j).exists_mem x
    by_cases z : t = 0
    · subst t
      have mem : j x ∈ (boundary k).support := (Set.ext_iff.mp (Scheme.IdealSheafData.range_subschemeι (boundary k)) (j x)).mp ⟨x,rfl⟩
      have inc : formIdeal k 1 (pivot k) ≤ boundary k := by rw [boundary_eq]; exact le_sup_right
      exact ((form_mem_support (pivot k) (j x)).mp (Scheme.IdealSheafData.support_antitone inc mem) ht).elim
    · exact (le_iSup V ⟨t,z⟩) ht
  obtain ⟨x,hx⟩ := boundary_all_pivots (k := k)
  exact FanoThreefolds.PanelB.Plucker.integral_of_common_charts V C (fun t => boundary_chart_isIntegral k t.val t.property) x (fun t => hx t.val t.property)

noncomputable abbrev inside (k : Type u) [Field k] := (formIdeal k 1 (pivot k)).comap (grassmannIdeal k).subschemeι

theorem inside_support {k : Type u} [Field k] (x : (grassmannIdeal k).subscheme) : x ∈ (inside k).support ↔ x ∉ subschemeChart (grassmannIdeal k).subschemeι 0 := by
  rw [inside, Scheme.IdealSheafData.support_comap]; exact form_mem_support (pivot k) _

theorem inside_integral (k : Type u) [Field k] [CharZero k] : IsIntegral (inside k).subscheme := by
  let j := (inside k).subschemeι ≫ (grassmannIdeal k).subschemeι
  have eq : j.ker = (boundary k).subschemeι.ker := by
    change ((inside k).subschemeι ≫ (grassmannIdeal k).subschemeι).ker = _
    rw [Scheme.IdealSheafData.ker_subschemeι, boundary_eq, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,inside,Stacks.IdealSheaf.map_comap_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι,sup_comm]
  let f := IsClosedImmersion.lift j (boundary k).subschemeι eq.le
  letI : IsIso f := IsClosedImmersion.isIso_lift j (boundary k).subschemeι eq
  letI := boundary_integral k
  exact IsIntegral.of_isIso f

theorem inside_cartier (k : Type u) [Field k] [CharZero k] : Stacks.Divisors.IsEffectiveCartierDivisor (inside k) := by
  let G := (grassmannIdeal k).subscheme
  let j := (grassmannIdeal k).subschemeι
  let T := twistingSheaf (polyGrading k 14) (1 : ℤ)
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 14) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 14) (1 : ℤ)
  let H := (Scheme.Modules.pullback j).obj T
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible G.sheaf.obj G.ringCatSheaf.property H := isInvertible_pullbackObj j T
  let z := degreeSection (polyGrading k 14) 1 (pivot k)
  let w := pullbackGlobalSections j T z
  letI : IsIntegral G := ambient_integral k
  have eqn : inside k = zeroScheme G H w := (Stacks.Divisors.zeroScheme_pullback j T z).symm
  rw [eqn]
  apply isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := G) H w
  intro hz
  obtain ⟨x,hx⟩ := ambient_all_pivots (k := k)
  have bot : inside k = ⊥ := by rw [eqn,hz]; exact AlgebraicGeometry.zeroScheme_zero (X := G) H
  exact (inside_support x).mp (by rw [bot,Scheme.IdealSheafData.support_bot]; trivial) (hx 0)

theorem ambient_normal (k : Type u) [Field k] : IsNormal (grassmannIdeal k).subscheme := by
  let G := (grassmannIdeal k).subscheme
  let j := (grassmannIdeal k).subschemeι
  let U : ULift.{u} (Fin 15) → G.affineOpens := fun t => ⟨subschemeChart j t.down,isAffineOpen_subschemeChart j t.down⟩
  have criterion : (∃ (I : Type u) (V : I → G.affineOpens), IsOpenCover (fun i => (V i : G.Opens)) ∧ ∀ i, IsNormalRing Γ(G,V i)) ↔ IsNormal G := (isNormal_tfae G).out 3 1 rfl rfl
  exact criterion.mp ⟨_,U,IsOpenCover.mk ((ULift.down_surjective.iSup_comp (subschemeChart j)).trans (iSup_subschemeChart_eq_top j)), fun t => IsNormalRing.congr (ambientChartEquiv k t.down) (IsNormalRing.of_isIntegrallyClosed (MvPolynomial (Vars.{u} t.down) k))⟩

theorem ambient_picard_cyclic (k : Type u) [Field k] [CharZero k] : ∃ g : (grassmannIdeal k).subscheme.picardGroup, Function.Surjective (zmultiplesHom (grassmannIdeal k).subscheme.picardGroup g) := by
  classical
  let G := (grassmannIdeal k).subscheme
  let E := inside k
  let U := subschemeChart (grassmannIdeal k).subschemeι 0
  letI : IsIntegral G := ambient_integral k
  letI : IsNormal G := ambient_normal k
  letI : IsLocallyNoetherian (AlgebraicGeometry.Proj (polyGrading k 14)) := Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  letI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian (grassmannIdeal k).subschemeι
  letI : IsIntegral E.subscheme := inside_integral k
  letI : Stacks.Divisors.IsEffectiveCartierDivisor E := inside_cartier k
  have comp : E.support.compl = U := by
    ext x; change (x ∉ (inside k).support) ↔ x ∈ subschemeChart (grassmannIdeal k).subschemeι 0; rw [inside_support,not_not]
  let e := (ambientChartEquiv k 0).trans U.topIso.symm.commRingCatIsoToRingEquiv
  refine ⟨Stacks.Divisors.picardClass E,FanoThreefolds.PanelB.picard_generated_of_affine_factorial_complement E ?_ ?_ ?_⟩
  · rw [comp]; exact isAffineOpen_subschemeChart _ _
  · rw [comp]; exact e.symm.toMulEquiv.isDomain _
  · rw [comp]; exact e.toMulEquiv.uniqueFactorizationMonoid inferInstance

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
