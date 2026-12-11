import FanoThreefolds.PanelEResidualFreeLocus

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open MMP.Threefold.Bridges (systemSection)

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] globalSectionsModule recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance (S : Scheme.{u}) : MonoidalCategory S.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal S.sheaf.obj S.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- If generation fails on the threefold, each *regular* integral anticanonical
surface has an effective fixed Cartier part whose complete residual linear system
has image of dimension less than two. Its basis, its open of definition, finiteness
of the complement, and its generation there are conclusions. -/
theorem anticanonicalFailure_residualImage_lt_two {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (d : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass A cls = r • L} 1 →
    ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) →
    ∀ (t : A.sections), t.eval (op ⊤) ≠ 0 →
    let S := zeroScheme X A (t.eval (op ⊤))
    letI : S.subscheme.Over (Spec (.of k)) := ⟨S.subschemeι ≫ s⟩
    let G := (Scheme.Modules.pullback S.subschemeι).obj A
    letI := isInvertible_pullbackObj S.subschemeι A
    IsRegular S.subscheme →
    ∃ (B : S.subscheme.IdealSheafData) (_ : Stacks.Divisors.IsEffectiveCartierDivisor B)
      (M : S.subscheme.Modules) (inv : Stacks.Ample.IsInvertibleModule S.subscheme M),
      letI := inv
      ∃ (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ G), fixedCompleteBaseIdeal G ≤ B ∧
        Function.Bijective ((fixedResidualMultiply M B ≫ e.hom).app ⊤) ∧
        ∃ (n : ℕ) (_ : 2 ≤ n) (v : Module.Basis (Fin (n+1)) k Γ(M,⊤)),
          let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S.subscheme M a
          letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ S.subschemeι ≫ s⟩
          let L := (Scheme.Modules.pullback U.ι).obj M
          letI := isInvertible_pullbackObj U.ι M
          let b (i : Fin (n+1)) := pullbackGlobalSections U.ι M (v i)
          (U : Set S.subscheme).Nonempty ∧ (U : Set S.subscheme)ᶜ.Finite ∧
          (∀ x : S.subscheme, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x)) ∧
          ∃ free : ⨆ c : Fin (n+1) → k, nonvanishingOpen U.toScheme L (systemSection b c) = ⊤,
            topologicalKrullDim (Set.range
              (morphismOfGeneratingSections k (Fin (n+1) → k) L (systemSection b) free)) < 2 := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s d
  refine fun amp rho index fail t nz => ?_
  let S := zeroScheme X A (t.eval (op ⊤))
  let p := S.subschemeι ≫ s
  letI : S.subscheme.Over (Spec (.of k)) := ⟨p⟩
  let G := (Scheme.Modules.pullback S.subschemeι).obj A
  letI : Stacks.Ample.IsInvertibleModule S.subscheme G := isInvertible_pullbackObj S.subschemeι A
  refine fun regular => ?_
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral S.subscheme := primitiveAmpleMember_isIntegral s d A amp
    (indexOneAnticanonicalGenerator s d amp rho index) t nz
  letI : IsProper p := properCutProjection s S
  letI : IsVariety k (S.subscheme ↘ Spec (.of k)) := (show IsVariety k p from { toIsIntegral := inferInstance })
  letI : IsLocallyNoetherian S.subscheme := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace S.subscheme := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian S.subscheme := {}
  have reg := isRegularSection_of_eval_top_ne_zero A t nz
  letI effS : Stacks.Divisors.IsEffectiveCartierDivisor S :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X A t).2 reg
  have ds : topologicalKrullDim S.subscheme = 2 :=
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s S effS (d := 2) d
  have ampleG : Scheme.Modules.IsAmple S.subscheme G := isAmple_pullback_of_isFinite S.subschemeι A amp
  have square := (anticanonicalMember_square_and_irregularity s d A (Iso.refl A) amp t reg ds).1
  have pos := selfIntersectionNumber_pos k p (𝟙 S.subscheme) 2 ds G ampleG
  have hG : 3 ≤ Module.finrank k (globalSectionsOverField k p G) := by
    change selfIntersectionNumber k p (𝟙 S.subscheme) 2 ds.le G =
      2 * (Module.finrank k (globalSectionsOverField k p G) : ℤ) - 4 at square
    omega
  letI : Nontrivial (globalSectionsOverField k p G) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : globalSectionsOverField k p G)
  let w := Stacks.SheafOfModules.sectionsOfTop G (x : Γ(G,⊤))
  have nw : w.eval (op ⊤) ≠ 0 := (Stacks.SheafOfModules.sectionsOfTop_eval_top G _).trans_ne hx
  obtain ⟨B,effB,base,V,onV,large⟩ := fixedBaseCartier regular G w nw
  letI := effB
  obtain ⟨M,invM,⟨e⟩⟩ := exists_fixedResidual_line G w nw B effB base
  letI := invM
  let f := fixedResidualMultiply M B ≫ e.hom
  have bij := fixedResidual_sections_bijective M G B base e
  let linear : globalSectionsOverField k p M →ₗ[k] globalSectionsOverField k p G :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation S.subscheme.ringCatSheaf (op (⊤ : S.subscheme.Opens))).map f)).hom
  have rank := (LinearEquiv.ofBijective linear bij).finrank_eq
  have hM : 3 ≤ Module.finrank k (globalSectionsOverField k p M) := rank ▸ hG
  have raw : 3 ≤ Module.finrank k Γ(M,⊤) := by
    unfold globalSectionsOverField at hM
    rw [appLE_top_top_eq_appTop] at hM
    exact hM
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k p M
  letI := moduleFinite_sections_of_isProper p M
  let n := Module.finrank k Γ(M,⊤) - 1
  have hdim : Module.finrank k Γ(M,⊤) = n+1 := by dsimp [n]; omega
  let v := Module.finBasisOfFinrankEq k Γ(M,⊤) hdim
  have onto : Function.Surjective (systemSection (k := k) (v : Fin (n+1) → Γ(M,⊤))) :=
    fun a => ⟨fun i => v.repr a i,(MMP.Threefold.Bridges.systemSection_apply _ _).trans (v.sum_repr a)⟩
  let U := ⨆ a : Γ(M,⊤), nonvanishingOpen S.subscheme M a
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ p⟩
  have avoid := fixedResidual_avoids_codimension_one M G B e bij.surjective V onV large
  obtain ⟨openNe,finite,closed⟩ := residualFreeLocus_finite ds M avoid
  have big (x : S.subscheme) (out : x ∉ U) : (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) := by
    by_contra! lt
    obtain ⟨a,hit⟩ := avoid x lt
    exact out (Opens.mem_iSup.mpr ⟨a,hit⟩)
  have free := residualBasis_generates_freeLocus M (v : Fin (n+1) → Γ(M,⊤)) onto
  refine ⟨B,effB,M,invM,e,base,bij,n,(by omega),v,openNe,finite,big,free,lt_of_not_ge ?_⟩
  intro image
  obtain ⟨c,nonzero,integral⟩ := exists_integralResidualMember_of_surfaceImage ds
    (isCohenMacaulay_of_isRegular regular) M (v : Fin (n+1) → Γ(M,⊤)) U openNe closed free image
  exact fail (anticanonicalGeneration_of_integralResidualMember s d A (Iso.refl A) amp t reg B M e base
    (systemSection v c) nonzero integral).2
end FanoThreefolds.PanelE
