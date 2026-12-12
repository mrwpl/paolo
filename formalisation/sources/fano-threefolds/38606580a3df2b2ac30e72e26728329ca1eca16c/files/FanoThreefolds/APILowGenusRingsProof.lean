import FanoThreefolds.APILowGenusRingsUnit04
import FanoThreefolds.APILowGenusRingsUnit08
import FanoThreefolds.APILowGenusRingsUnit10
import FanoThreefolds.APIK3SectionsProof

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelG.RegularCut

universe u
namespace FanoThreefolds.PanelE.API20261207
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
  cutBaseInvertible cutTwistInvertible doubleQuadricTwistInvertible
  Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem singleton_regular {k : Type u} [Field k] {N d : ℕ}
    (f : polyGrading k N d) (nz : f.val ≠ 0) (hd : 0 < d) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (N+1)) k) [f.val] := by
  let R := MvPolynomial (Fin (N+1)) k
  refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff R _).2 (fun _ _ h => mul_left_cancel₀ nz h), ?_⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_singleton]
  apply Ne.symm
  apply ne_top_of_le_ne_top (RingHom.ker_ne_top (MvPolynomial.constantCoeff : R →+* k))
  apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
  change f.val.coeff 0 = 0
  exact f.property.coeff_eq_zero (by simpa using hd.ne)

theorem lowGenusRingsStatement_proved : LowGenusRingsStatement.{u} := by
  classical
  refine fun k _ _ _ X s _ _ dim ample rho index => ?_
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s (inferInstance : IsProjectiveVariety k s).isProjective
  constructor
  · intro volume
    obtain ⟨π, complete, F, nz, smoothBranch, branchIdeal, cover, model⟩ :=
      (genusTwoRecognitionStatement_proved k X s dim ample rho index volume).2.2
    obtain ⟨base,⟨pol⟩,_,fin,flat,rank⟩ := complete
    obtain ⟨v,bij,_⟩ := cover
    let splitting := doubleCoverModuleIsoOfCoordinates π (sexticLine k) v bij
    subst s
    let P := DoubleSolidBase k
    let p := projToSpecCoeff k 3
    letI : IsFinite π := fin
    letI : Flat π := flat
    letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := rank
    letI : Surjective π := Stacks.Morphisms.surjective_of_isFiniteLocallyFreeOfRank π 2 (by decide)
    letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
    letI : IsSchemeTheoreticallyDominant π := IsSchemeTheoreticallyDominant.of_isDominant π
    letI : X.Over (Spec (.of k)) := ⟨π ≫ p⟩
    let t : CutTower k 3 (𝟙 P) [] := .nil
    have baseRank (d : ℤ) :
        Module.finrank k (globalSectionsOverField k (𝟙 P ≫ p) (cutTwist (𝟙 P) d)) =
        Module.finrank k (globalSectionsOverField k p (doubleSolidTwist k d)) := by
      rw [Category.id_comp]
      simp only [finrank_globalSectionsOverField]
      exact finrank_cohomologyOverField_eq_of_iso k p ((Scheme.Modules.pullbackId P).app _) 0
    have coverRank (n : ℕ) :
        Module.finrank k (globalSectionsOverField k (π ≫ p) (cutTwist π n)) =
        Module.finrank k (globalSectionsOverField k (𝟙 P ≫ p) (cutTwist (𝟙 P) n)) +
        Module.finrank k (globalSectionsOverField k (𝟙 P ≫ p) (cutTwist (𝟙 P) ((n : ℤ)-3))) := by
      rw [baseRank,baseRank]
      have h := doubleSolidPullbackTwist_rank π (-3) n splitting
      rw [show -3 + (n : ℤ) = n-3 by omega] at h
      exact h
    obtain ⟨φ,z,G,graded,baseKer,sq,ind,span⟩ := doubleCoverCoordinates (w := 3) π (inferInstance : Surjective π).surj
      π (𝟙 P) (Category.comp_id π) (π.ker_eq_bot.trans (Scheme.Hom.ker_eq_bot_of_isIso _).symm)
      t (by change 0 < 3; decide) (by rw [Scheme.Hom.ker_eq_bot_of_isIso,formsIdeal_nil]) _ pol (by decide) coverRank
    exact weightedCover_single φ z G.val G.2 (by decide) graded (by simpa using baseKer) sq ind span

  constructor
  · intro volume
    obtain ⟨j, finite, complete, embedded | double⟩ :=
      LowGenus.genusThreeRecognitionStatement_proved k X s dim ⟨ample, rho, index, volume⟩
    · left
      obtain ⟨closed, F, nz, ker⟩ := embedded
      obtain ⟨base,⟨pol⟩,_⟩ := complete
      subst s
      letI : IsClosedImmersion j := closed
      exact regularCutPresentation j _ pol (fun _ : Fin 1 => 4) (fun _ => F) (by decide)
        (singleton_regular F nz (by decide)) (by
          rw [iSup_const]
          exact ker)
    · right
      obtain ⟨Q,nq,kerQ,_,intX,intQ,π,fin,dom,tri,onto,_,flat,b,_,_,alg,_⟩ := double
      obtain ⟨base,⟨pol⟩,_⟩ := complete
      subst s
      let i := j.ker.subschemeι
      let p := projToSpecCoeff k 4
      letI : IsIntegral j.ker.subscheme := intQ
      letI : IsFinite π := fin
      letI : Flat π := flat
      letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
      letI : X.Over (Spec (.of k)) := ⟨j ≫ p⟩
      let d := fun _ : Fin 1 => 2
      let qs : ∀ a, polyGrading k 4 (d a) := fun _ => Q
      have ker : i.ker = ⨆ a, equationIdeal (qs a) := by
        change i.ker = ⨆ _ : Fin 1, equationIdeal Q
        rw [iSup_const]
        exact j.ker.ker_subschemeι.trans kerQ
      let t := projectiveCutTower d qs i (singleton_regular Q nq (by decide)) ker
      have rank (n : ℕ) : Module.finrank k (globalSectionsOverField k (j ≫ p) (cutTwist j n)) =
          Module.finrank k (globalSectionsOverField k (i ≫ p) (cutTwist i n)) +
          Module.finrank k (globalSectionsOverField k (i ≫ p) (cutTwist i ((n:ℤ)-2))) := by
        let T := ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k 4) (n:ℤ)
        let e : cutTwist j n ≅ doubleQuadricTwist i π n :=
          (Scheme.Modules.pullbackCongr tri.symm).app T ≪≫ ((Scheme.Modules.pullbackComp π i).app T).symm
        have coeff : j ≫ p = π ≫ i ≫ p := by rw [← Category.assoc,tri]
        letI (r : ℤ) : (restrictedTwist i r).IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k (i ≫ p) _
        letI (r : ℤ) := finiteDimensional_cohomologyOverField_of_isProper k (i ≫ p) (restrictedTwist i r) 0
        obtain ⟨split⟩ := doubleQuadricCohomology i π b alg (i ≫ p) n 0
        simp only [finrank_globalSectionsOverField]
        rw [finrank_cohomologyOverField_eq_of_iso k (j ≫ p) e 0,coeff]
        exact split.finrank_eq.trans Module.finrank_prod
      obtain ⟨φ,z,G,graded,baseKer,sq,ind,span⟩ := doubleCoverCoordinates (w := 2) π onto j i tri
        j.ker.ker_subschemeι.symm t (by change 1 < 4; decide)
        (ker.trans (formsIdeal_ofFn d qs).symm) _ pol (by decide) rank
      exact weightedCover_pair φ z G.val Q.val G.2 (by decide) Q.2 nq graded (by simpa [formList,qs] using baseKer) sq ind span

  constructor
  · intro volume
    obtain ⟨j, closed, complete, Q, F, regular, ker⟩ :=
      LowGenus.genusFourRecognitionStatement_proved k X s dim ⟨ample, rho, index, volume⟩
    obtain ⟨base,⟨pol⟩,_⟩ := complete
    subst s
    letI : IsClosedImmersion j := closed
    let d (i : Fin 2) := if i.val = 0 then 2 else 3
    let eqs : ∀ i, polyGrading k 5 (d i) := Fin.cases Q (Fin.cases F (fun i => Fin.elim0 i))
    apply regularCutPresentation j _ pol d eqs (by decide) regular
    rw [ker]
    apply le_antisymm
    · exact sup_le (le_iSup (fun i => equationIdeal (eqs i)) (0 : Fin 2))
        (le_iSup (fun i => equationIdeal (eqs i)) (1 : Fin 2))
    · apply iSup_le
      intro i
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right
  · intro volume
    obtain ⟨j, closed, complete, Q, R, T, regular, ker⟩ :=
      LowGenus.genusFiveRecognitionStatement_proved k X s dim ⟨ample, rho, index, volume⟩
    obtain ⟨base,⟨pol⟩,_⟩ := complete
    subst s
    letI : IsClosedImmersion j := closed
    exact regularCutPresentation j _ pol (fun _ : Fin 3 => 2) (GenusFive.quadricList Q R T)
      (by decide) regular (ker.trans (GenusFive.tripleIdeal_as_sup Q R T))
end FanoThreefolds.PanelE.API20261207
