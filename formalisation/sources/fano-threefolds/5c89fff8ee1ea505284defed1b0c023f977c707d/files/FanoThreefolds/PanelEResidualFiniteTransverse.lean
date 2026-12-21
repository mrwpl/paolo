import FanoThreefolds.PanelEResidualMixedOriginal
import FanoThreefolds.PanelEResidualPunctureGeneration

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace IsLocalRing
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open MMP.Threefold.Bridges (systemSection)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible globalSectionsModule
@[instance_reducible] noncomputable local instance finiteTransverseTensor (S : Scheme.{u}) : MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

local elab "transverseClosed%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEResidualPuncturePencil `FanoThreefolds.PanelE.closed_regularPuncture)

local elab "transverseLocalDim%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore
    `FanoThreefolds.PanelEResidualPuncturePencil `FanoThreefolds.PanelE.residual_closed_stalk_dimension)

/-- If the complete base ideal requires more than two generators only at
finitely many points, and has a nonzero first jet at each of them, then the
anticanonical sheaf is generated on the original smooth threefold. -/
theorem anticanonicalGeneration_of_finiteTransverse_nonTwoGenerated
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (d : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
    let good := completeBase_twoGeneratorOpen A
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ((good : Set X)ᶜ).Finite →
    (∀ x : X, x ∉ good → ¬ AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) x ≤
      maximalIdeal (X.presheaf.stalk x)^2) →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  let good := completeBase_twoGeneratorOpen A
  refine fun ample rho idx finite originalJet => ?_
  obtain ⟨t,nz,intD,finW,regW,effB,base,agree⟩ :=
    exists_originalMember_cartierBase_off_regularPunctures s d ample rho idx finite originalJet
  let D := zeroScheme X A (t.eval (op ⊤))
  let S := D.subscheme
  let W := D.subschemeι ⁻¹ᵁ good
  let p := D.subschemeι ≫ s
  letI : S.Over (Spec (.of k)) := ⟨p⟩
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral S := intD
  letI : IsProper p := properCutProjection s D
  letI : IsVariety k p := { toIsIntegral := inferInstance }
  letI : IsProper (S ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  letI : IsVariety k (S ↘ Spec (.of k)) := inferInstanceAs (IsVariety k p)
  letI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian S := {}
  letI : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace p
  let G := (Scheme.Modules.pullback D.subschemeι).obj A
  letI : Stacks.Ample.IsInvertibleModule S G := isInvertible_pullbackObj D.subschemeι A
  let J := fixedCompleteBaseIdeal G
  let B := (J.comap W.ι).map W.ι
  letI : Stacks.Divisors.IsEffectiveCartierDivisor B := effB
  have reg := isRegularSection_of_eval_top_ne_zero A t nz
  have effD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  have ds : topologicalKrullDim S = 2 :=
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D effD (d := 2) d
  have cm := cartierCutCohenMacaulay D effD (isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field s))
  have ampleG := isAmple_pullback_of_isFinite D.subschemeι A ample
  obtain ⟨square,van⟩ := anticanonicalMember_square_and_irregularity s d A (Iso.refl _) ample t reg ds
  change selfIntersectionNumber k p (𝟙 S) 2 ds.le G =
    2*(Module.finrank k (globalSectionsOverField k p G):ℤ)-4 at square
  have rankG : 3 ≤ Module.finrank k (globalSectionsOverField k p G) := by
    have pos := selfIntersectionNumber_pos k p (𝟙 S) 2 ds G ampleG
    omega
  letI : Nontrivial (globalSectionsOverField k p G) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : globalSectionsOverField k p G)
  let w := Stacks.SheafOfModules.sectionsOfTop G (a : Γ(G,⊤))
  have nw : w.eval (op ⊤) ≠ 0 := (Stacks.SheafOfModules.sectionsOfTop_eval_top G _).trans_ne ha
  obtain ⟨M,invM,⟨e⟩⟩ := exists_fixedResidual_line G w nw B effB base
  letI : Stacks.Ample.IsInvertibleModule S M := invM
  let f := fixedResidualMultiply M B ≫ e.hom
  have bij := fixedResidual_sections_bijective M G B base e
  have onW := residualFree_on_cartierAgreement G M B e bij.surjective W agree
  let linear : globalSectionsOverField k p M →ₗ[k] globalSectionsOverField k p G :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation S.ringCatSheaf (op (⊤ : S.Opens))).map f)).hom
  have rank := (LinearEquiv.ofBijective linear bij).finrank_eq
  have rankM : 3 ≤ Module.finrank k (globalSectionsOverField k p M) := rank.symm ▸ rankG
  have raw : 3 ≤ Module.finrank k Γ(M,⊤) := (residualRank_globalSections (k := k) M) ▸ rankM
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p M
  letI := moduleFinite_sections_of_isProper p M
  let n := Module.finrank k Γ(M,⊤) - 1
  have count : Module.finrank k Γ(M,⊤) = n+1 := by dsimp [n]; omega
  let v := Module.finBasisOfFinrankEq k Γ(M,⊤) count
  have onto : Function.Surjective (systemSection (k := k) (v : Fin (n+1) → Γ(M,⊤))) :=
    fun b => ⟨fun j => v.repr b j,(MMP.Threefold.Bridges.systemSection_apply _ _).trans (v.sum_repr b)⟩
  let U := ⨆ b : Γ(M,⊤), nonvanishingOpen S M b
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  have wle : W ≤ U := fun x hx => Opens.mem_iSup.mpr (onW x hx)
  have fu : ((U : Set S)ᶜ).Finite := finW.subset (fun _ hx xw => hx (wle xw))
  have regularU (x : S) (hx : x ∉ U) := regW x (fun xw => hx (wle xw))
  have closedU (x : S) (hx : x ∉ U) : IsClosed ({x} : Set S) := transverseClosed% U fu x hx
  have big (x : S) (hx : x ∉ U) : (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) := by
    have rd : ringKrullDim (S.presheaf.stalk x) = 2 := transverseLocalDim% p ds x (closedU x hx)
    rw [← coheight_eq_codimension_closureSingleton]
    apply WithBot.coe_le_coe.mp
    rw [← ringKrullDim_stalk_eq_coheight,rd]
    exact (WithBot.coe_ofNat (α := ℕ∞) 2).le
  have avoid (x : S) (low : codimension (IrreducibleCloseds.closureSingleton x) < (2 : ℕ∞)) :
      ∃ a : Γ(M,⊤), x ∈ nonvanishingOpen S M a := by
    apply Opens.mem_iSup.mp (show x ∈ U from ?_)
    by_contra miss
    exact (not_lt_of_ge (big x miss)) low
  obtain ⟨live,_,_⟩ := residualFreeLocus_finite ds M avoid
  have free := residualBasis_generates_freeLocus M (v : Fin (n+1) → Γ(M,⊤)) onto
  have fromMember (b : Γ(M,⊤)) (nb : b ≠ 0) (ic : IsIntegral (zeroScheme S M b).subscheme) :=
    (anticanonicalGeneration_of_integralResidualMember s d A (Iso.refl _) ample t reg B M e base b nb ic).2
  let L := (Scheme.Modules.pullback U.ι).obj M
  letI := isInvertible_pullbackObj U.ι M
  let b (j : Fin (n+1)) := pullbackGlobalSections U.ι M (v j)
  let image := Set.range (morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free)
  by_cases large : 2 ≤ topologicalKrullDim image
  · obtain ⟨c,nc,ic⟩ := exists_integralResidualMember_of_surfaceImage (k := k) (S := S) ds cm M
      (v : Fin (n+1) → Γ(M,⊤)) U live closedU free large
    exact fromMember (systemSection v c) nc ic
  · have countG : Module.finrank k (globalSectionsOverField k p G) = n+1 :=
      rank.symm.trans ((residualRank_globalSections (k := k) M).trans count)
    have upper : selfIntersectionNumber k p (𝟙 S) 2 ds.le G ≤ 2*(n:ℤ)-2 := by
      rw [countG] at square
      omega
    have globalM := residualPuncture_smallSystem_generates (k := k) (S := S) ds cm van G M ampleG B e
      (n := n) (by omega) v upper live fu regularU big free (lt_of_not_ge large)
    rcases generatedCompleteSystem_integralMember_or_curve (k := k) (S := S) M rankM globalM with member | pencil
    · obtain ⟨a,na,ia⟩ := member
      exact fromMember a na ia
    · obtain ⟨Y,q,_,proper,dy,g,dom,tri,T,invT,⟨pol⟩⟩ := pencil
      letI := proper
      letI := dom
      letI := invT
      exact False.elim (anticanonicalMember_excludes_residualCurveMap s d ample rho idx t nz B base
        q dy g tri T ⟨whiskerRightIso pol (Stacks.Divisors.divisorSheaf B) ≪≫ e⟩)

end FanoThreefolds.PanelE
