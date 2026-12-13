import FanoThreefolds.LowGenusThreeImageEquation
import FanoThreefolds.LowGenusThreeQuadricTest
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistGlobalSectionsPolynomial
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.TwistSectionsAreForms
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSmooth

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveSpace.Cohomology
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
variable {k : Type u} [Field k]

private noncomputable def hyperplaneSections (k : Type u) [Field k] :
    polyGrading k 4 1 →ₗ[k] globalSectionsOverField k (projToSpecCoeff k 4)
      (twistingSheaf (polyGrading k 4) 1) where
  toFun := degreeSection (polyGrading k 4) 1
  map_add' := degreeSection_add k 4 1
  map_smul' c a := by
    let P := AlgebraicGeometry.Proj (polyGrading k 4)
    let T : P.Modules := twistingSheaf (polyGrading k 4) 1
    let act (r : Γ(P,⊤)) (t : Γ(T,⊤)) : Γ(T,⊤) := r • t
    change degreeSection (polyGrading k 4) 1 (c • a) =
      act (((Scheme.ΓSpecIso (.of k)).inv ≫ (projToSpecCoeff k 4).appLE ⊤ ⊤ (by simp)).hom c)
        (degreeSection (polyGrading k 4) 1 a)
    rw [ΓSpecIso_inv_comp_appLE_hom_eq_coeffScalar]
    exact (degreeSection_smul k 4 1 c a).symm

private theorem form_nonvanishing (n : ℕ) (b : polyGrading k 4 n)
    (x : AlgebraicGeometry.Proj (polyGrading k 4)) :
    x ∈ Stacks.Ample.nonvanishingLocus (X := AlgebraicGeometry.Proj (polyGrading k 4))
      (twistingSheaf (polyGrading k 4) (n : ℤ)) (degreeSection (polyGrading k 4) n b) ↔
      b.val ∉ x.asHomogeneousIdeal.toIdeal := by
  apply Stacks.AlgebraicGeometry.ProjTwistPowers.mem_nonvanishingLocus_degreeSection_iff_of_eq
    (polyGrading k 4) (mul_one n).symm b
  rw [Stacks.AlgebraicGeometry.ProjTwistPowers.whereInvertible_one_eq_top _
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top _ k)]
  trivial

/-- A quadratic hypersurface which is the image of this complete primitive
anticanonical system is smooth over the supplied field. -/
theorem completeQuadricImage_smooth [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (v : AtVolume s dim 4) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (complete : CompletePolarization s j) (F : polyGrading k 4 2) (nz : F.val ≠ 0)
    (ker : j.ker = PanelG.quadricThreefoldIdeal k F) :
    Smooth (j.ker.subschemeι ≫ projToSpecCoeff k 4) := by
  classical
  obtain ⟨tri,⟨pol⟩,bj⟩ := complete
  subst s
  let P := AlgebraicGeometry.Proj (polyGrading k 4)
  let q := projToSpecCoeff k 4
  let H := sheafDual (canonicalBundle (j ≫ q))
  let L : P.Modules := twistingSheaf (polyGrading k 4) 1
  letI : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible (j ≫ q) dim
  letI : Stacks.Ample.IsInvertibleModule P L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 4)
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback j).obj L) := isInvertible_pullbackObj j L
  rcases quadricJacobian_or_linearSections F nz with jac | ⟨a,c,d,an,cn,dn,van⟩
  · exact Stacks.ProjectiveChart.smooth_of_ker_eq_zeroScheme F j.ker.subschemeι
      (j.ker.ker_subschemeι.trans ker) jac
  · exfalso
    let e : (Scheme.Modules.pullback j).obj L ≅ H := pol
    let T : polyGrading k 4 1 →ₗ[k] globalSectionsOverField k (j ≫ q) H :=
      (globalSectionsOverFieldMap k (j ≫ q) e.hom).hom.comp
        ((recognitionRestriction q L j).comp (hyperplaneSections k))
    have valTop (b : polyGrading k 4 1) : T b =
        e.hom.app ⊤ (pullbackSectionTop j L ((hyperplaneSections k) b)) := rfl
    have val (b : polyGrading k 4 1) : T b =
        e.hom.app ⊤ (pullbackGlobalSections j L (degreeSection (polyGrading k 4) 1 b)) := by
      let t : Γ(L,⊤) := (hyperplaneSections k) b
      exact (valTop b).trans (congrArg (fun z : Γ((Scheme.Modules.pullback j).obj L,⊤) =>
        e.hom.app ⊤ z) (pullbackGlobalSections_eq_pullbackSectionTop j L t).symm)
    have inj : Function.Injective T := by
      intro b b' same
      exact (Stacks.ProjectiveSpace.Cohomology.bijective_degreeSection_mvPolynomial k 4 1).1
        (bj.1 (Scheme.Modules.hom_app_injective e (op ⊤)
          ((valTop b).symm.trans (same.trans (valTop b')))))
    have bright (b : polyGrading k 4 1) (x : X) : x ∈ nonvanishingOpen X H (T b) ↔
        b.val ∉ (j x).asHomogeneousIdeal.toIdeal := by
      let t := degreeSection (polyGrading k 4) 1 b
      have nv := (Stacks.Ample.nonvanishingLocus_congr e (pullbackGlobalSections j L t)).trans
        (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections j L t).symm
      change x ∈ Stacks.Ample.nonvanishingLocus H (T b) ↔ _
      rw [val b]
      exact (Set.ext_iff.mp nv x).trans (form_nonvanishing 1 b (j x))
    have outside (b : polyGrading k 4 1) (h : b ∉ Submodule.span k {a}) :
        T b ∉ Submodule.span k {T a} := by
      intro mem
      obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp mem
      exact h (Submodule.mem_span_singleton.mpr ⟨z,inj ((T.map_smul z a).trans hz)⟩)
    let checks : Finset (globalSectionsOverField k (j ≫ q) H) := {T c,T d}
    have off (t : globalSectionsOverField k (j ≫ q) H) (ht : t ∈ checks) :
        t ∉ Submodule.span k {T a} := by
      change t ∈ insert (T c) {T d} at ht
      rcases Finset.mem_insert.mp ht with rfl | hd
      · exact outside c cn
      · rw [Finset.mem_singleton.mp hd]
        exact outside d dn
    obtain ⟨x,_,hx,avoids⟩ := primitiveMember_closedPoint_avoid_sections (j ≫ q) dim H (Iso.refl H)
      v.1 (indexOneAnticanonicalGenerator (j ≫ q) dim v.1 v.2.1 v.2.2.1)
      (T a) (fun z => an (inj (z.trans T.map_zero.symm))) checks off
    let m := (j x).asHomogeneousIdeal.toIdeal
    have ma : a.val ∈ m := by
      by_contra h
      exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H (T a) x).mp
        ((bright a x).2 h) hx
    have mc : c.val ∉ m := (bright c x).1 (avoids (T c) (by simp [checks]))
    have md : d.val ∉ m := (bright d x).1 (avoids (T d) (by simp [checks]))
    let L2 : P.Modules := twistingSheaf (polyGrading k 4) 2
    letI : Stacks.Ample.IsInvertibleModule P L2 :=
      Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf (polyGrading k 4)
        (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 4) 2
    have mf : F.val ∈ m := by
      by_contra h
      have onF : j x ∈ (PanelG.quadricThreefoldIdeal k F).support := ker ▸ j.range_subset_ker_support ⟨x,rfl⟩
      exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L2
        (degreeSection (polyGrading k 4) 2 F) (j x)).mp ((form_nonvanishing 2 F (j x)).2 h) onF
    have le : Ideal.span {F.val,a.val} ≤ m := by
      apply Ideal.span_le.mpr
      intro z hz
      rcases Set.mem_insert_iff.mp hz with hf | ha
      · exact hf.symm ▸ mf
      · exact (Set.mem_singleton_iff.mp ha).symm ▸ ma
    have hp : m.IsPrime := (j x).isPrime
    exact (hp.mem_or_mem ((hp.radical_le_iff.mpr le) van)).elim mc md

end FanoThreefolds.PanelE.LowGenus
