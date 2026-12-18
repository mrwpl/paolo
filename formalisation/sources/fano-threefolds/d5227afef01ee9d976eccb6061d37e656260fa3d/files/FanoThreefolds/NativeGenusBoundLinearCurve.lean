import FanoThreefolds.NativeGenusBoundConicLine
import FanoThreefolds.LowGenusFormRestriction
import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.PanelGRegularCutNumerics
import StacksFrontier.Topology.Dimension.ClosedSubsetDimension

/-! A degree-one integral curve in projective space is a linear
projective line as a scheme. The ideal on the original threefold is
obtained by pulling back its independent linear equations. -/

open AlgebraicGeometry CategoryTheory Module
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line
open LowGenus GenericLine

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {m : ℕ} {C Y : Scheme.{u}}

private theorem rank_one_forms (k : Type u) [Field k] (m : ℕ) :
    finrank k (One k m) = m + 1 :=
  (finrank_eq_card_basis (variableBasis k m)).trans (Fintype.card_fin _)

/-- An independent family of m−1 linear equations is the full scheme
ideal of a linear embedding of projective one-space in projective m-space. -/
theorem line_equations (size : 2 ≤ m) (L : Fin (m-1) → One k m)
    (ind : LinearIndependent k L) :
    ∃ (b : Fin (m+1) → One k 1) (span : Submodule.span k (Set.range b) = ⊤),
      (embedding b span).ker = ⨆ a, PanelG.RegularCut.equationIdeal (L a) := by
  letI : Module.Finite k (One k m) := Module.Finite.of_basis (variableBasis k m)
  letI : Module.Finite k (One k 1) := Module.Finite.of_basis (variableBasis k 1)
  let U := Submodule.span k (Set.range L)
  have dimU : finrank k U = m-1 := (finrank_span_eq_card ind).trans (Fintype.card_fin _)
  have dim : finrank k (One k m ⧸ U) = finrank k (One k 1) := by
    have total := U.finrank_quotient_add_finrank
    rw [dimU,rank_one_forms] at total
    rw [rank_one_forms]
    omega
  let e : (One k m ⧸ U) ≃ₗ[k] One k 1 := LinearEquiv.ofFinrankEq _ _ dim
  let f := e.toLinearMap.comp U.mkQ
  have onto : Function.Surjective f := e.surjective.comp U.mkQ_surjective
  let b : Fin (m+1) → One k 1 := f ∘ variableBasis k m
  have span : Submodule.span k (Set.range b) = ⊤ := by
    change Submodule.span k (Set.range (f ∘ variableBasis k m)) = ⊤
    rw [Set.range_comp,Submodule.span_image,
      (variableBasis k m).span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr onto
  have E : linearPart b = f := by
    apply (variableBasis k m).ext
    intro a
    exact (congrArg (linearPart b) (variableBasis_apply k m a)).trans (linearPart_variable b a)
  have ker : Submodule.span k (Set.range L) = LinearMap.ker (linearPart b) := by
    rw [E]
    exact ((LinearMap.ker_comp_of_ker_eq_bot U.mkQ e.ker).trans U.ker_mkQ).symm
  exact ⟨b,span,embedding_kernel b span L
    (polynomial_kernel b (linearPart_surjective b span) L ker)⟩

private theorem iso_line (f : C ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    [IsClosedImmersion f] (dc : topologicalKrullDim C = 1) : IsIso f := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  have dp : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 1)) = 1 := by
    simpa only [Nat.cast_one] using PanelG.RegularCut.polynomialProj_dimension k 1
  have all : Set.range f.base = Set.univ := by
    by_contra h
    have lt := topologicalKrullDim_lt_of_isClosed_ne_univ f.isClosedEmbedding.isClosed_range h
      (by rw [dp]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 1))
    rw [topologicalKrullDim_range_eq f,dc,dp] at lt
    exact lt_irrefl _ lt
  letI : Surjective f := ⟨Set.range_eq_univ.mp all⟩
  exact isIso_of_isClosedImmersion_of_surjective f

set_option maxHeartbeats 450000 in
theorem degree_one_is_line [IsAlgClosed k] [IsIntegral C]
    (j : C ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion j]
    (size : 2 ≤ m) (dc : topologicalKrullDim C = 1)
    (deg : invertibleCurveDegree k (j ≫ projToSpecCoeff k m) dc.le
      (PanelG.RegularCut.cutTwist j 1) = 1) :
    ∃ (b : Fin (m+1) → One k 1) (span : Submodule.span k (Set.range b) = ⊤)
      (e : C ≅ AlgebraicGeometry.Proj (polyGrading k 1)),
      e.hom ≫ embedding b span = j ∧
      ∃ L : Fin (m-1) → One k m, LinearIndependent k L ∧
        j.ker = ⨆ a, PanelG.RegularCut.equationIdeal (L a) := by
  let t := j ≫ projToSpecCoeff k m
  let M : C.Modules := PanelG.RegularCut.cutTwist j 1
  letI : Stacks.Ample.IsInvertibleModule C M := PanelG.RegularCut.cutTwistInvertible j _
  have d : invertibleCurveDegree k t dc.le M = 1 := deg
  have low : finrank k (globalSectionsOverField k t M) ≤ 2 := by
    have bound := Flag.curve_bound t dc M (by rw [d]; decide)
    rw [d] at bound
    rw [finrank_globalSectionsOverField k t M]
    omega
  have dim : m-1 + finrank k (globalSectionsOverField k t M) ≤ finrank k (One k m) := by
    rw [rank_one_forms]
    omega
  obtain ⟨L,ind,van⟩ := existsIndependentEquations j 1 (m-1) (by omega) dim
  obtain ⟨b,span,ker⟩ := line_equations size L ind
  let g := embedding b span
  have le : g.ker ≤ j.ker := ker.le.trans (iSup_le van)
  let f := IsClosedImmersion.lift g j le
  have fac : f ≫ g = j := IsClosedImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (f ≫ g) := fac.symm ▸ (inferInstance : IsClosedImmersion j)
  letI : IsClosedImmersion f := IsClosedImmersion.of_comp_isClosedImmersion f g
  letI : IsIso f := iso_line f dc
  exact ⟨b,span,asIso f,fac,L,ind,(congrArg Scheme.Hom.ker fac).symm.trans
    ((Scheme.Hom.ker_comp_of_isIso f g).trans ker)⟩

private theorem embedded_degree (s : Y ⟶ Spec (.of k)) [IsProper s]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion j]
    (comm : j ≫ projToSpecCoeff k m = s) (pol : PanelG.RegularCut.cutTwist j 1 ≅ H)
    (i : C ⟶ Y) [IsClosedImmersion i] (dc : topologicalKrullDim C = 1)
    (deg : MMP.Mori.degreeOn k s i dc.le H = 1) :
    invertibleCurveDegree k ((i ≫ j) ≫ projToSpecCoeff k m) dc.le
      (PanelG.RegularCut.cutTwist (i ≫ j) 1) = 1 := by
  let L : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
  let M : C.Modules := PanelG.RegularCut.cutTwist (i ≫ j) 1
  letI : Stacks.Ample.IsInvertibleModule C M := PanelG.RegularCut.cutTwistInvertible _ _
  let N := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule C N := isInvertible_pullbackObj i H
  let e : M ≅ N :=
    ((Scheme.Modules.pullbackComp i j).app L).symm ≪≫ (Scheme.Modules.pullback i).mapIso pol
  have base (p q : C ⟶ Spec (.of k)) [IsProper p] [IsProper q] (eq : p = q) :
      invertibleCurveDegree k p dc.le M = invertibleCurveDegree k q dc.le M := by
    cases eq
    rfl
  exact (base ((i ≫ j) ≫ projToSpecCoeff k m) (i ≫ s) (by rw [Category.assoc,comm])).trans
    ((invertibleCurveDegree_eq_of_iso k (i ≫ s) dc.le e).trans deg)

set_option maxHeartbeats 500000 in
/-- The original degree-one subscheme itself, with its original ideal,
is the image of the polarized projective line. -/
theorem linear_curve [IsAlgClosed k] (s : Y ⟶ Spec (.of k)) [IsProper s]
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsClosedImmersion j]
    (size : 2 ≤ m) (comm : j ≫ projToSpecCoeff k m = s) (pol : PanelG.RegularCut.cutTwist j 1 ≅ H)
    (D : Y.IdealSheafData) [IsIntegral D.subscheme] (dc : topologicalKrullDim D.subscheme = 1)
    (deg : MMP.Mori.degreeOn k s D.subschemeι dc.le H = 1) :
    ∃ (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y), IsClosedImmersion i ∧
      i.ker = D ∧ i ≫ s = projToSpecCoeff k 1 ∧
      Nonempty ((Scheme.Modules.pullback i).obj H ≅ twistingSheaf (polyGrading k 1) 1) ∧
      (∃ (b : Fin (m+1) → One k 1) (span : Submodule.span k (Set.range b) = ⊤),
        i ≫ j = embedding b span) ∧
      ∃ L : Fin (m-1) → One k m, LinearIndependent k L ∧ D = hyperplaneSystem j L := by
  obtain ⟨b,span,e,fac,L,ind,ker⟩ := degree_one_is_line (D.subschemeι ≫ j) size dc
    (embedded_degree s H j comm pol D.subschemeι dc deg)
  let i := e.inv ≫ D.subschemeι
  have line : i ≫ j = embedding b span := by
    change (e.inv ≫ D.subschemeι) ≫ j = _
    rw [Category.assoc,← fac,e.inv_hom_id_assoc]
  have base : i ≫ s = projToSpecCoeff k 1 := by
    rw [← comm,← Category.assoc,line,embedding_over]
  have cl : i.ker = D := (Scheme.Hom.ker_comp_of_isIso e.inv D.subschemeι).trans D.ker_subschemeι
  let T := twistingSheaf (polyGrading k m) (1 : ℤ)
  refine ⟨i,inferInstance,cl,base,⟨(Scheme.Modules.pullback i).mapIso pol.symm ≪≫
    (Scheme.Modules.pullbackComp i j).app T ≪≫
    (Scheme.Modules.pullbackCongr line).app T ≪≫ twistIso b span 1⟩,⟨b,span,line⟩,L,ind,?_⟩
  have K : D.map j = ⨆ a, PanelG.RegularCut.equationIdeal (L a) := ker
  exact (Scheme.IdealSheafData.comap_map_of_isClosedImmersion D j).symm.trans
    ((congrArg (fun I => Scheme.IdealSheafData.comap I j) K).trans
      ((Scheme.IdealSheafData.map_gc j).l_iSup (f := fun a => PanelG.RegularCut.equationIdeal (L a))))

end FanoThreefolds.PanelE.GenusBound.Line
