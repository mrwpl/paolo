import FanoThreefolds.PanelEResidualFiniteTransverse
import FanoThreefolds.PanelEPointGenericJets

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The complete base stalk has zero first jet precisely when every section
of the original line has zero first jet. This includes the zero section. -/
theorem completeBase_stalk_le_iff_sections {X : Scheme.{u}} (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (x : X) (J : Ideal (X.presheaf.stalk x)) :
    AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤ J ↔
      ∀ v : Γ(A,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A v) x ≤ J := by
  constructor
  · intro total v
    exact (AlgebraicGeometry.IdealSheafData.stalk_mono
      (le_iSup (fun v : Γ(A,⊤) => zeroScheme X A v) v) x).trans total
  · intro each
    let f := pairFrameAt A x
    let coeff (v : Γ(A,⊤)) := pairFrameGerm A f.chart f.equiv x f.mem v
    have span : AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x =
        Ideal.span (Set.range coeff) :=
      Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A (id : Γ(A,⊤) → Γ(A,⊤)) x f.chart f.mem f.equiv
    rw [span, Ideal.span_le]
    rintro _ ⟨v,rfl⟩
    have eqn : AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A v) x = Ideal.span {coeff v} :=
      Stacks.Divisors.stalk_zeroScheme_eq_span_germ A v f.chart f.equiv _ rfl x f.mem
    have inclusion : Ideal.span {coeff v} ≤ J := eqn ▸ each v
    exact inclusion (Ideal.subset_span (Set.mem_singleton (coeff v)))

local elab "singularBaseClosed%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEResidualPuncturePencil `FanoThreefolds.PanelE.closed_regularPuncture)

/-- Failure of generation produces a single closed point on the original
threefold at which the complete base ideal both requires more than two
generators and lies inside the square of the maximal ideal. -/
theorem anticanonicalFailure_hasClosedDoubledNonTwoGeneratedStalk
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (d : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI inv : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    let I := fixedCompleteBaseIdeal A
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) →
    ∃ x : X, IsClosed ({x} : Set X) ∧ x ∈ I.support ∧
      (¬ ∃ a b : X.presheaf.stalk x, AlgebraicGeometry.IdealSheafData.stalk I x = Ideal.span {a,b}) ∧
      AlgebraicGeometry.IdealSheafData.stalk I x ≤ maximalIdeal (X.presheaf.stalk x)^2 := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  let I := fixedCompleteBaseIdeal A
  refine fun ample rho idx failure => ?_
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := {}
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  let good := completeBase_twoGeneratorOpen A
  have on (x : X) (bad : x ∉ good) : x ∈ I.support := by
    by_contra outside
    apply bad
    refine ⟨1,1,?_⟩
    change AlgebraicGeometry.IdealSheafData.stalk I x = Ideal.span {(1 : X.presheaf.stalk x),1}
    rw [(AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support I x).2 outside]
    simp only [Set.insert_eq_of_mem (Set.mem_singleton (1 : X.presheaf.stalk x)), Ideal.span_singleton_one]
  rcases nonTwoGeneratedBase_finite_or_integralCurve (d := 3) d.le A with finite | ⟨B,intB,dimB,inside⟩
  · by_contra none
    apply failure
    apply anticanonicalGeneration_of_finiteTransverse_nonTwoGenerated s d ample rho idx finite
    intro x bad double
    exact none ⟨x,singularBaseClosed% good finite x bad,on x bad,bad,double⟩
  · letI : IsIntegral B.subscheme := intB
    have everywhere := completeBase_double_along_curve_of_bad_generic s
      (isRegular_of_smooth_over_field s) d A B dimB (inside (genericPoint B.subscheme).2)
    have inhabited : (B.support : Set X).Nonempty :=
      ⟨B.subschemeι (genericPoint B.subscheme),(genericPoint B.subscheme).2⟩
    obtain ⟨x,hx,closed⟩ := B.support.isClosed.exists_closed_singleton inhabited
    exact ⟨x,closed,on x (inside hx),inside hx,(completeBase_stalk_le_iff_sections A x _).2 (everywhere x hx)⟩

end FanoThreefolds.PanelE
