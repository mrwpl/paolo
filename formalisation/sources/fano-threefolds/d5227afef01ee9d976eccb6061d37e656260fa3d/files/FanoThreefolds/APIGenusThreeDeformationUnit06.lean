import FanoThreefolds.APIGenusThreeDeformationUnit09
import FanoThreefolds.PanelEPointProjAtlas
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.RingTheory.HomogeneousQuotient Stacks.ProjectiveChart

universe u
namespace FanoThreefolds.PanelE.API20261208
open API20261207
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- Compute the scheme-theoretic quartic ideal on each of the five standard affine charts. -/
theorem quartic_proj_kernel {B : Type u} [CommRing B] [Algebra k B] {D : ℕ → Submodule k B}
    [GradedAlgebra D] (ψ : polyGrading k 4 →+*ᵍ D)
    (onto : Function.Surjective ψ) (F : polyGrading k 4 4)
    (ker : RingHom.ker ψ.toRingHom = Ideal.span {F.val}) :
    (Proj.map ψ (Proj.irrelevant_le_map_of_surjective ψ onto)).ker = quarticAuxiliaryIdeal F := by
  let hψ := Proj.irrelevant_le_map_of_surjective ψ onto
  let j := Proj.map ψ hψ
  letI : IsClosedImmersion j := Proj.isClosedImmersion_map_of_surjective' ψ onto
  let J := quarticAuxiliaryIdeal F
  let U : Fin 5 → (AlgebraicGeometry.Proj (polyGrading k 4)).affineOpens := fun i =>
    ⟨Proj.basicOpen (polyGrading k 4) (X i), isAffineOpen_basicOpen_X (R := k) i⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U
    (Stacks.ProjectiveSpace.iSup_basicOpen_X_eq_top k (Fin 5)) fun i => ?_
  let deh := dehomCoeff k i
  let e := sectionsChartEquiv k i
  have localEq : J.ideal (U i) = Ideal.span {e (deh F.val)} := by
    rw [← J.ker_subschemeι, Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F J.subschemeι J.ker_subschemeι i
  change j.ker.ideal (U i) = J.ideal (U i)
  rw [localEq, Scheme.Hom.ker_apply]
  have hx := X_mem_degree_one k i
  have test (n : ℕ) (p : MvPolynomial (Fin 5) k) (hp : p ∈ polyGrading k 4 (n • 1)) :
      e (deh p) ∈ RingHom.ker (j.app (U i).1).hom ↔ ∃ l : ℕ, X i ^ l * p ∈ Ideal.span {F.val} := by
    change sectionsChartEquiv k i (dehomCoeff k i p) ∈
      RingHom.ker ((Proj.map ψ hψ).app (Proj.basicOpen (polyGrading k 4) (X i))).hom ↔ _
    rw [sectionsChartEquiv_dehomCoeff k i n p hp]
    change (Proj.awayToSection _ _).hom (Away.mk _ hx n p hp) ∈
      RingHom.ker ((Proj.map ψ hψ).app (Proj.basicOpen (polyGrading k 4) (X i))).hom ↔ _
    rw [Stacks.ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff ψ hψ hx Nat.one_pos,
      Stacks.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff]
    exact Iff.of_eq (congrArg (fun I : Ideal (MvPolynomial (Fin 5) k) =>
      ∃ l : ℕ, X i ^ l * p ∈ I) ker)
  apply le_antisymm
  · intro z hz
    obtain ⟨v,rfl⟩ := e.surjective z
    obtain ⟨n,p,hp,eq⟩ := Away.mk_surjective _ hx (chartRingEquiv k i v)
    have ev : deh p = v := (chartRingEquiv k i).injective ((chartRingEquiv_dehomCoeff k i n p hp).trans eq)
    obtain ⟨l,hl⟩ := (test n p hp).mp (ev.symm ▸ hz)
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hl
    apply Ideal.mem_span_singleton.mpr
    refine ⟨e (deh c), ?_⟩
    have hh := congrArg (fun v => e (deh v)) hc
    simpa only [map_mul,map_pow,show deh (X i) = 1 from dehomCoeff_X_self k i,one_pow,one_mul,ev] using hh
  · apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact (test 4 F.val (by simpa using F.property)).mpr ⟨0,by simp⟩

/-- For invertible parameter the five original coordinates generate, and the only
relation among them is the eliminated quartic. -/
theorem quartic_of_move (Q : polyGrading k 4 2) (G : polyGrading k 4 4)
    (a : k) (ha : a ≠ 0) (nz : Q.val ^ 2 - a ^ 2 • G.val ≠ 0) :
    QuarticMember (((coverPair Q G).move a).toSpec) := by
  classical
  let W := (coverPair Q G).move a
  let R := MvPolynomial (Fin 5) k
  let mk := Ideal.Quotient.mkₐ k W.ideal.toIdeal
  let φ : R →ₐ[k] W.coordinateRing := mk.comp (rename Fin.castSucc)
  let y := mk (X (Fin.last 5))
  have rel₁ : φ Q.val = a • y := by
    apply sub_eq_zero.mp
    change mk (rename Fin.castSucc Q.val) - a • mk (X (Fin.last 5)) = 0
    rw [← map_smul, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have rel₂ : y ^ 2 = φ G.val := by
    apply sub_eq_zero.mp
    change mk (X (Fin.last 5)) ^ 2 - mk (rename Fin.castSucc G.val) = 0
    rw [← map_pow, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let F : polyGrading k 4 4 := ⟨Q.val^2 - a^2 • G.val,
    (polyGrading k 4 4).sub_mem (SetLike.pow_mem_graded 2 Q.property) ((polyGrading k 4 4).smul_mem _ G.property)⟩
  have ker : RingHom.ker φ.toRingHom = Ideal.span {F.val} := by
    apply le_antisymm
    · let θ := coverMap (AlgHom.id k R) (a⁻¹ • Q.val)
      have θbase (p : R) : θ (rename Fin.castSucc p) = p := coverMap_base _ _ _
      have θlast : θ (X (Fin.last 5)) = a⁻¹ • Q.val := coverMap_last _ _
      have hθ : W.ideal.toIdeal ≤ (Ideal.span {F.val}).comap θ.toRingHom := by
        apply Ideal.span_le.mpr
        rintro p (rfl | hp)
        · change θ (rename Fin.castSucc Q.val - a • X (Fin.last 5)) ∈ Ideal.span {F.val}
          rw [map_sub,map_smul,θbase,θlast,smul_smul,mul_inv_cancel₀ ha,one_smul,sub_self]
          exact Ideal.zero_mem _
        · obtain rfl := Set.mem_singleton_iff.mp hp
          change θ (X (Fin.last 5)^2 - rename Fin.castSucc G.val) ∈ Ideal.span {F.val}
          rw [map_sub,map_pow,θbase,θlast,smul_pow]
          have h := ((Ideal.span {F.val}).restrictScalars k).smul_mem (a⁻¹ ^ 2)
            (Ideal.mem_span_singleton_self F.val)
          change a⁻¹ ^ 2 • (Q.val^2 - a^2 • G.val) ∈ Ideal.span {F.val} at h
          simpa only [smul_sub,smul_smul,← mul_pow,inv_mul_cancel₀ ha,one_pow,one_smul] using h
      intro p hp
      have mem : rename Fin.castSucc p ∈ W.ideal.toIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hp
      have h : θ (rename Fin.castSucc p) ∈ Ideal.span {F.val} := hθ mem
      rw [θbase] at h
      exact h
    · apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      change φ (Q.val^2 - a^2 • G.val) = 0
      rw [map_sub,map_pow,map_smul,rel₁,smul_pow,rel₂,sub_self]
  have onto : Function.Surjective φ := by
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change mk p ∈ φ.range
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨C c, ?_⟩
      exact congrArg mk (MvPolynomial.rename_C Fin.castSucc c)
    | add p q hp hq => rw [map_add]; exact φ.range.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]; apply φ.range.mul_mem hp
      refine Fin.lastCases ?_ (fun b => ?_) i
      · refine ⟨a⁻¹ • Q.val, ?_⟩
        change φ (a⁻¹ • Q.val) = y
        rw [map_smul,rel₁,smul_smul,inv_mul_cancel₀ ha,one_smul]
      · exact ⟨X b, congrArg mk (MvPolynomial.rename_X Fin.castSucc b)⟩
  let ψ : polyGrading k 4 →+*ᵍ W.grading :=
    { toRingHom := φ.toRingHom
      map_mem := by
        intro n p hp
        apply quotientGrading_mk_mem
        intro d hd
        simpa only [Finsupp.weight_eq_sum,nsmul_eq_mul,Nat.cast_id,coverWeights] using
          (base_weight 2 p hp d (MvPolynomial.mem_support_iff.mpr hd)) }
  let j := Proj.map ψ (Proj.irrelevant_le_map_of_surjective ψ onto)
  refine ⟨j,F,Proj.isClosedImmersion_map_of_surjective' ψ onto,nz,quartic_proj_kernel ψ onto F ker,?_⟩
  have scalar : CommRingCat.ofHom (algebraMap k (polyGrading k 4 0)) ≫
      CommRingCat.ofHom ψ.gradedZeroRingHom = CommRingCat.ofHom (algebraMap k (W.grading 0)) := by
    rw [← CommRingCat.ofHom_comp]
    congr 1
    exact RingHom.ext fun c => Subtype.ext (φ.commutes c)
  rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec,
    Stacks.ProjectiveCohomology.projModelToSpec_eq,
    Stacks.ProjectiveCohomology.polyDegreeZeroHom_eq_ofHom_algebraMap]
  change Proj.map ψ _ ≫ Proj.toSpecZero _ ≫ Spec.map _ =
    Proj.toSpecZero W.grading ≫ Spec.map (CommRingCat.ofHom (algebraMap k (W.grading 0)))
  rw [Proj.map_toSpecZero_assoc, ← Spec.map_comp, scalar]

end
end FanoThreefolds.PanelE.API20261208
