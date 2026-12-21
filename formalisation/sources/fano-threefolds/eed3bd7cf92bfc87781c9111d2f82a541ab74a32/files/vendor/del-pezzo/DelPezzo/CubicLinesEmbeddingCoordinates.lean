import DelPezzo.CubicLinesProposal
import DelPezzo.CastelnuovoCubicDegree
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneIsProjectiveSpace
import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersectionLeadingTerm

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.ProjectiveSpace.Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo.CubicLines

variable {k : Type u} [Field k]

/-- A surjective graded substitution that preserves coefficients induces a morphism over k. -/
theorem projMap_over_coeff {m n : ℕ} (φ : polyGrading k m →+*ᵍ polyGrading k n)
    (hs : Function.Surjective φ) (hc : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) :
    Proj.map φ (Proj.irrelevant_le_map_of_surjective φ hs) ≫ projToSpecCoeff k m =
      projToSpecCoeff k n := by
  have hzero : φ.gradedZeroRingHom.comp (algebraMap k (polyGrading k m 0)) =
      algebraMap k (polyGrading k n 0) := by
    ext1 a
    exact Subtype.ext (hc a)
  simp only [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    ← Stacks.ProjectiveCohomology.toSpecZero_comp_Spec_map_ofHom_algebraMap,
    Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hzero]

/-- Every binary linear form has a linear lift through the graded quotient. The
coordinate substitution on the entire ring is evaluation at the four linear images. -/
theorem graded_line_coordinates (φ : polyGrading k 3 →+*ᵍ polyGrading k 1)
    (hs : Function.Surjective φ) (hc : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) :
    (∀ i : Fin 4, φ (MvPolynomial.X i) ∈ polyGrading k 1 1) ∧
      (∀ b : polyGrading k 1 1, ∃ a : polyGrading k 3 1, φ a.1 = b.1) ∧
      (φ : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) k) =
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i => φ (MvPolynomial.X i)) := by
  refine ⟨fun i => φ.map_mem (MvPolynomial.isHomogeneous_X k i), ?_, ?_⟩
  · intro b
    obtain ⟨a, ha⟩ := Proj.gradedAddHom_surjective_of_surjective φ hs 1 b
    exact ⟨a, congrArg Subtype.val ha⟩
  · apply MvPolynomial.ringHom_ext
    · intro a
      simpa using hc a
    · intro j
      simp

/-- The four homogeneous coordinates of the embedded line span the full
two-dimensional space of binary linear forms over the original field. -/
theorem graded_line_coordinate_span (φ : polyGrading k 3 →+*ᵍ polyGrading k 1)
    (hs : Function.Surjective φ) (hc : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) :
    Submodule.span k (Set.range (fun i : Fin 4 => φ (MvPolynomial.X i))) = polyGrading k 1 1 := by
  let a : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k :=
    { (φ : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) k) with commutes' := hc }
  have image : (polyGrading k 3 1).map a.toLinearMap =
      Submodule.span k (Set.range (fun i : Fin 4 => φ (MvPolynomial.X i))) := by
    rw [show polyGrading k 3 1 = _ from MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← image]
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact φ.map_mem hy
  · intro x hx
    obtain ⟨p, eq⟩ := (graded_line_coordinates φ hs hc).2.1 ⟨x, hx⟩
    exact ⟨p, p.2, eq⟩

/-- A polarized embedding of the projective line has a nonzero linear equation
whenever the ambient degree-one forms have dimension strictly greater than two. -/
private theorem exists_linear_equation {n : ℕ}
    (j : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (hj : j ≫ projToSpecCoeff k n = projToSpecCoeff k 1)
    (e : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k n) 1) ≅
      twistingSheaf (polyGrading k 1) 1)
    (hr : 2 < Module.finrank k (polyGrading k n 1)) :
    ∃ F : polyGrading k n 1, (F : MvPolynomial (Fin (n+1)) k) ≠ 0 ∧
      pullbackGlobalSections j (twistingSheaf (polyGrading k n) 1)
        (degreeSection (polyGrading k n) 1 F) = 0 := by
  let H := twistingSheaf (polyGrading k n) (1 : ℤ)
  let ρ : twistSectionsModule k n 1 →ₗ[k] twistSectionsModule k 1 1 := {
    toFun := fun t => e.hom.val.app (Opposite.op ⊤) (pullbackSectionTop j H t)
    map_add' := fun a b =>
      (congrArg (fun y => e.hom.val.app (Opposite.op ⊤) y) (pullbackSectionTop_add j H a b)).trans
        ((e.hom.val.app (Opposite.op ⊤)).hom.map_add _ _)
    map_smul' := fun c t => by
      have h := pullbackSectionTop_smul j H (baseRingMap (projToSpecCoeff k n) c) t
      rw [baseRingMap_comp _ _ j hj c] at h
      exact (congrArg (fun y => e.hom.val.app (Opposite.op ⊤) y) h).trans
        ((e.hom.val.app (Opposite.op ⊤)).hom.map_smul _ _) }
  let f := ρ.comp (degreeSectionLinear k n 1)
  have rk : Module.finrank k (twistSectionsModule k 1 1) = 2 := by
    have rf : Module.finrank k (polyGrading k 1 1) = 2 := by
      rw [MvPolynomial.finrank_homogeneousSubmodule]; decide
    exact (LinearEquiv.ofBijective _ (bijective_degreeSectionLinear (A := k) 1 1)).finrank_eq.symm.trans rf
  letI : Module.Finite k (polyGrading k n 1) := Module.finite_of_finrank_pos (by omega)
  letI : Module.Finite k (twistSectionsModule k 1 1) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨F, z, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by rw [rk]; exact hr))
  refine ⟨F, fun h => nz (Subtype.ext h), ?_⟩
  let t := degreeSection (polyGrading k n) 1 F
  have z' : e.hom.val.app (Opposite.op ⊤) (pullbackSectionTop j H t) = 0 := z
  have van : pullbackSectionTop j H t = 0 := Scheme.Modules.hom_app_injective e (Opposite.op ⊤)
    (z'.trans (map_zero (e.hom.val.app (Opposite.op ⊤)).hom).symm)
  exact (pullbackGlobalSections_eq_pullbackSectionTop j H t).trans van

/-- Cutting by a linear equation factors the original embedding through a
coefficient-preserving graded hyperplane quotient, preserving its polarization. -/
private theorem linear_hyperplane_step (m : ℕ)
    (j : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ AlgebraicGeometry.Proj (polyGrading k (m+1))) [IsClosedImmersion j]
    (hj : j ≫ projToSpecCoeff k (m+1) = projToSpecCoeff k 1)
    (ej : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k (m+1)) 1) ≅
      twistingSheaf (polyGrading k 1) 1)
    (hr : 2 < Module.finrank k (polyGrading k (m+1) 1)) :
    ∃ (φ : polyGrading k (m+1) →+*ᵍ polyGrading k m) (hs : Function.Surjective φ),
      (∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a) ∧
      ∃ q : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ AlgebraicGeometry.Proj (polyGrading k m), IsClosedImmersion q ∧
        q ≫ Proj.map φ (Proj.irrelevant_le_map_of_surjective φ hs) = j ∧
        q ≫ projToSpecCoeff k m = projToSpecCoeff k 1 ∧
        Nonempty ((Scheme.Modules.pullback q).obj (twistingSheaf (polyGrading k m) 1) ≅
          twistingSheaf (polyGrading k 1) 1) := by
  obtain ⟨F, hn, hz⟩ := exists_linear_equation j hj ej hr
  obtain ⟨φ, hs, hker, hzero⟩ := Stacks.ProjectiveSpace.exists_gradedHom_ker_span_degreeOne F hn
  let hφ := Proj.irrelevant_le_map_of_surjective φ hs
  let v := Proj.map φ hφ
  letI : IsClosedImmersion v := Proj.isClosedImmersion_map_of_surjective hφ hs
  let H := twistingSheaf (polyGrading k (m+1)) (1 : ℤ)
  let gen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin ((m+1)+1)) k
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k (m+1)) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k (m+1)) (1 : ℤ)
  have hc (a : k) : φ (MvPolynomial.C a) = MvPolynomial.C a :=
    congrArg Subtype.val (DFunLike.congr_fun hzero a)
  have le : v.ker ≤ j.ker := by
    rw [show v.ker = _ from Stacks.ProjectiveSpace.ker_projMap_eq_zeroScheme
      (polyGrading k (m+1)) (polyGrading k m) φ hφ hs gen F hker]
    exact (ProjectiveSpectrum.Proj.pullbackGlobalSections_degreeSection_eq_zero_iff_zeroScheme_le_ker
      (polyGrading k (m+1)) j F).1 hz
  let q := IsClosedImmersion.lift v j le
  have hq : q ≫ v = j := IsClosedImmersion.lift_fac v j le
  letI : IsClosedImmersion (q ≫ v) := hq ▸ (inferInstance : IsClosedImmersion j)
  obtain ⟨ev⟩ := Stacks.ProjectiveSpace.nonempty_pullbackTwist_projMap
    (polyGrading k (m+1)) (polyGrading k m) φ hφ hs gen (1 : ℤ)
  refine ⟨φ, hs, hc, q, IsClosedImmersion.of_comp_isClosedImmersion q v, hq, ?_, ?_⟩
  · rw [← projMap_over_coeff φ hs hc, ← Category.assoc]
    exact (congrArg (· ≫ projToSpecCoeff k (m+1)) hq).trans hj
  · exact ⟨(Scheme.Modules.pullback q).mapIso ev.symm ≪≫ (Scheme.Modules.pullbackComp q v).app H ≪≫
      (Scheme.Modules.pullbackCongr hq).app H ≪≫ ej⟩

/-- A closed immersion from the polynomial projective line to itself is surjective,
by dimension, and therefore an isomorphism onto the reduced target. -/
private theorem isIso_closed_projectiveLine_self
    (q : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ AlgebraicGeometry.Proj (polyGrading k 1)) [IsClosedImmersion q] : IsIso q := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  have hd := topologicalKrullDim_projectiveLineProj k
  have full : Set.range q.base = Set.univ := by
    by_contra ne
    have lt := topologicalKrullDim_lt_of_isClosed_ne_univ q.isClosedEmbedding.isClosed_range ne
      (by rw [show topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 1)) = 1 from hd]
          exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    exact (lt_irrefl _) ((topologicalKrullDim_range_eq q) ▸ lt)
  letI : Surjective q := ⟨Set.range_eq_univ.mp full⟩
  exact isIso_of_isClosedImmersion_of_surjective q

/-- The closed image of a polarized projective line in projective three-space is
the projective linear subspace of a graded linear substitution over the ground field. -/
theorem isLinearLine_of_polarized_projectiveLine
    (j : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ AlgebraicGeometry.Proj (polyGrading k 3)) [IsClosedImmersion j]
    (hj : j ≫ projToSpecCoeff k 3 = projToSpecCoeff k 1)
    (e : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 3) 1) ≅
      twistingSheaf (polyGrading k 1) 1) : IsLinearLine k j.ker := by
  obtain ⟨φ, hs, hc, q, hq, wq, oq, ⟨eq⟩⟩ := linear_hyperplane_step 2 j hj e
    (by rw [MvPolynomial.finrank_homogeneousSubmodule]; decide)
  letI : IsClosedImmersion q := hq
  obtain ⟨ψ, ht, hd, r, hr, wr, _, _⟩ := linear_hyperplane_step 1 q oq eq
    (by rw [MvPolynomial.finrank_homogeneousSubmodule]; decide)
  letI : IsClosedImmersion r := hr
  letI : IsIso r := isIso_closed_projectiveLine_self r
  refine ⟨ψ.comp φ, ht.comp hs, fun a => (congrArg ψ (hc a)).trans (hd a), ?_⟩
  rw [← wq, ← wr, Category.assoc, Scheme.Hom.ker_comp_of_isIso]
  exact congrArg Scheme.Hom.ker (Proj.map_comp φ ψ _ _).symm

/-- Scheme-level recognition in both directions, including the ground-field triangle
and the actual pullback of the hyperplane line bundle. -/
theorem isLinearLine_iff_polarized_projectiveLine
    (L : (AlgebraicGeometry.Proj (polyGrading k 3)).IdealSheafData) :
    IsLinearLine k L ↔ ∃ j : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ AlgebraicGeometry.Proj (polyGrading k 3),
      IsClosedImmersion j ∧ L = j.ker ∧ j ≫ projToSpecCoeff k 3 = projToSpecCoeff k 1 ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 3) 1) ≅
        twistingSheaf (polyGrading k 1) 1) := by
  constructor
  · rintro ⟨φ, hs, hc, rfl⟩
    let hφ := Proj.irrelevant_le_map_of_surjective φ hs
    exact ⟨Proj.map φ hφ, Proj.isClosedImmersion_map_of_surjective hφ hs, rfl,
      projMap_over_coeff φ hs hc, Stacks.ProjectiveSpace.nonempty_pullbackTwist_projMap
        _ _ φ hφ hs (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 4) k) 1⟩
  · rintro ⟨j, hj, rfl, w, ⟨e⟩⟩
    letI : IsClosedImmersion j := hj
    exact isLinearLine_of_polarized_projectiveLine j w e

end DelPezzo.CubicLines
