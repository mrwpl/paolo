import FanoThreefolds.NativeGenusBoundNumerics
import FanoThreefolds.NativeGenusBoundProjection
import FanoThreefolds.LowGenusCompleteSystem
import FanoThreefolds.LowGenusImageEquations
import FanoThreefolds.LowGenusPrimitiveEquations

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound
open LowGenus
open Projection (count count_succ count_pos image_lowRank)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

private theorem quadric_dimension (k : Type u) [Field k] (n : ℕ) :
    Module.finrank k (polyGrading k (n+6) 2) = count (n+1) + 4 * (n+4) + 6 := by
  change Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin (n+7)) k 2) = _
  rw [MvPolynomial.finrank_homogeneousSubmodule,Fintype.card_fin]
  change count (n+5) = _
  rw [count_succ (n+4),count_succ (n+3),count_succ (n+2),count_succ (n+1)]
  omega

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (hd : topologicalKrullDim X = 3)

/-- In projective dimension n + 6 the image of a complete double map would
have degree n + 4 and at least the minimal-degree count of quadratic equations. -/
theorem double_equations {n : ℕ} (v : AtVolume s hd (2 * (n : ℤ) + 8))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) (c : CompletePolarization s j)
    [ix : IsIntegral X] [iy : IsIntegral j.ker.subscheme] (p : X ⟶ j.ker.subscheme)
    [fp : IsFinite p] [dp : IsDominant p] (factor : p ≫ j.ker.subschemeι = j)
    (two : @degreeOver X j.ker.subscheme p ix iy
      ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType p).mp fp).2 dp = 2) :
    ∃ F : Fin (count (n+1)) → polyGrading k (n+6) 2, LinearIndependent k F ∧
      ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ j.ker := by
  let i := j.ker.subschemeι
  let q := i ≫ projToSpecCoeff k (n+6)
  let L := PanelG.RegularCut.cutTwist i 1
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  letI : IsProper q := inferInstanceAs (IsProper (i ≫ projToSpecCoeff k (n+6)))
  letI : Stacks.Ample.IsInvertibleModule _ L := PanelG.RegularCut.cutTwistInvertible i 1
  obtain ⟨dy,deg⟩ := imageDegree s hd v j c p factor
  rw [two] at deg
  have volume : selfIntersectionNumber k q (𝟙 _) 3 dy.le L = (n : ℤ) + 4 := by
    change (2 : ℤ) * selfIntersectionNumber k q (𝟙 _) 3 dy.le L = 2 * (n : ℤ) + 8 at deg
    omega
  have ample := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k (n+6))
  have bound := squareSections_le_four_cube_add_six q dy i rfl L
    (Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion i _ ample) (Iso.refl _)
  rw [volume] at bound
  let e := PanelB.polynomialPullbackTwistPower i L (Iso.refl _) 2
  have rank := (finrank_globalSectionsOverField k q _).trans
    ((finrank_cohomologyOverField_eq_of_iso k q e 0).trans (finrank_globalSectionsOverField k q _).symm)
  obtain ⟨F,hF,onF⟩ := existsIndependentEquations i 2 (count (n+1)) (count_pos _) (by
    change count (n+1) + Module.finrank k (globalSectionsOverField k q
      (PanelG.RegularCut.cutTwist i (2 : ℤ))) ≤ _
    rw [quadric_dimension k n,rank]
    omega)
  exact ⟨F,hF,fun a => (onF a).trans j.ker.ker_subschemeι.le⟩

/-- The actual primitive anticanonical class excludes the degree-two branch
of the complete system in every genus at least five. -/
theorem no_double {n : ℕ} (v : AtVolume s hd (2 * (n : ℤ) + 8))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) (comp : CompletePolarization s j) :
    ¬ DoubleMapToImage j := by
  rintro ⟨integralX, integralY, p, finite, dom, factor, _, two⟩
  letI : IsIntegral X := integralX
  letI : IsIntegral j.ker.subscheme := integralY
  letI : IsFinite p := finite
  letI : IsDominant p := dom
  let i := j.ker.subschemeι
  let L := twistingSheaf (polyGrading k (n+6)) 1
  obtain ⟨F, ind, eqs⟩ := double_equations s hd v j comp p factor two
  obtain ⟨dy,_⟩ := imageDegree s hd v j comp p factor
  have full : Function.Injective (pullbackSectionTop (p ≫ i) L) := by
    rw [show p ≫ i = j from factor]
    exact comp.2.2.1
  have nd : Function.Injective (pullbackSectionTop i L) := by
    intro a b h
    apply full
    apply Scheme.Modules.inv_app_injective ((Scheme.Modules.pullbackComp p i).app L) (op ⊤)
    have middle := congrArg (pullbackSectionTop p ((Scheme.Modules.pullback i).obj L)) h
    exact (pullbackSectionTop_comp p i L a).trans
      (middle.trans (pullbackSectionTop_comp p i L b).symm)
  have ker : i.ker = j.ker := j.ker.ker_subschemeι
  obtain ⟨Q, nz, eq, prod⟩ := image_lowRank i dy nd F ind
    (fun a => (eqs a).trans ker.ge)
  exact completeMap_noTwoProducts s hd v j comp Q nz (eq.trans ker.le) prod

theorem embedded_at_volume (n : ℕ) (v : AtVolume s hd (2 * (n : ℤ) + 8)) :
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6)),
      IsClosedImmersion j ∧ CompletePolarization s j := by
  obtain ⟨j,_,comp,closed | double⟩ := fixedAmbientMap s hd (n+6) v (by omega)
  · exact ⟨j,closed,comp⟩
  · exact (no_double s hd v j comp double).elim

/-- The complete system of an intrinsic rank-one index-one Fano threefold
of genus at least five embeds it over the original field in projective
space of dimension g + 1. -/
theorem embedded_of_large_genus :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A :=
      PanelG.threefoldAnticanonicalInvertible s hd
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    5 ≤ anticanonicalGenus s →
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k ((anticanonicalGenus s).toNat + 1)),
      IsClosedImmersion j ∧ CompletePolarization s j := by
  refine fun ample rho index large => ?_
  obtain ⟨_,_,vol,_,_⟩ := intrinsic_numbers s hd ample rho index
  let n := (anticanonicalGenus s - 5).toNat
  have eq : (anticanonicalGenus s).toNat + 1 = n + 6 := by unfold n; omega
  have v : AtVolume s hd (2 * (n : ℤ) + 8) :=
    ⟨ample,rho,index,vol.trans (by unfold n; omega)⟩
  rw [eq]
  exact embedded_at_volume s hd n v

/-- Reduction to the original-field embedded cases. Both the embedding
and its complete anticanonical polarization are derived above. -/
theorem genusBound_of_no_embedded
    (obstruction : ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
      (Y : Scheme.{u}) (t : Y ⟶ Spec (.of K)) [IsProjectiveVariety K t] [Smooth t]
      (dim : topologicalKrullDim Y = 3) (n : ℕ),
      AtVolume t dim (2 * (n : ℤ) + 8) → (n = 6 ∨ 8 ≤ n) →
      ∀ j : Y ⟶ AlgebraicGeometry.Proj (polyGrading K (n+6)), IsClosedImmersion j →
        CompletePolarization t j → False) :
    GenusBoundStatement.{u} := by
  apply genusBound_iff_volumeExclusion.mpr
  refine fun K _ _ _ Y t _ _ dim ample rho index bad => ?_
  obtain ⟨_,_,vol,_,_⟩ := intrinsic_numbers t dim ample rho index
  have alt := (forbiddenVolume_iff vol).mp bad
  let n := (anticanonicalGenus t - 5).toNat
  have v : AtVolume t dim (2 * (n : ℤ) + 8) :=
    ⟨ample,rho,index,vol.trans (by unfold n; omega)⟩
  obtain ⟨j,closed,comp⟩ := embedded_at_volume t dim n v
  exact obstruction K Y t dim n v (by unfold n; omega) j closed comp

end FanoThreefolds.PanelE.GenusBound
