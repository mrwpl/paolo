import FanoThreefolds.NativeGenusBoundTangentProjection
import FanoThreefolds.PanelEPointFiniteBase
import StacksFrontier.AlgebraicGeometry.ProductFamilyTwist.Basic

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (divisorSheaf IsEffectiveCartierDivisor)
open Stacks.SheafOfModules (pullbackPicardHom pullbackPicardHom_picardClass)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
open LowGenus

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance canonicalTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}

/-- Identify the scheme centre, including its reduced structure. -/
theorem point_ideal (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] :
    ∃ (x : Y) (closed : IsClosed ({x} : Set Y)),
      p.ker = Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds Y) := by
  let t := Classical.arbitrary (Spec (.of k))
  have rng : Set.range p = {p t} :=
    Set.range_eq_singleton (fun y => congrArg (fun z => p z) (Subsingleton.elim y t))
  have closed : IsClosed ({p t} : Set Y) := by
    rw [← rng]
    exact p.isClosedEmbedding.isClosed_range
  have supp : p.ker.support = (⟨{p t},closed⟩ : Closeds Y) := by
    apply Closeds.ext
    change (p.ker.support : Set Y) = {p t}
    rw [Scheme.Hom.support_ker,rng,closed.closure_eq]
  have rad : p.ker.radical = p.ker := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.IdealSheafData.radical_ideal,Scheme.Hom.ker_apply]
    exact (Ideal.radical_eq_iff).2 <| (RingHom.ker_isRadical_iff_reduced_of_surjective
      (p.app_surjective U.1 U.2)).2 inferInstance
  refine ⟨p t,closed,?_⟩
  rw [← supp,Scheme.IdealSheafData.vanishingIdeal_support,rad]

private theorem add_class (L M N : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X M]
    [Stacks.Ample.IsInvertibleModule X N] (e : L ⊗ M ≅ N) :
    pointLineClass L + pointLineClass M = pointLineClass N :=
  (Stacks.SheafOfModules.picardClass_schemeTensor X L M _ _).symm.trans
    ((X.picardClass_eq_iff _ _ _ _).2 ⟨e⟩)

private theorem canonical_line (s : X ⟶ Spec (.of k)) [v : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) : Stacks.Ample.IsInvertibleModule X (canonicalBundle s) := by
  letI := v.toIsVariety
  letI := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  exact Stacks.Discriminant.isInvertible_relativeDifferentialForms s 3

private theorem canonical_pair (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    letI := canonical_line s dim
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    pointLineClass (sheafDual (canonicalBundle s)) + pointLineClass (canonicalBundle s) = 0 := by
  let K := canonicalBundle s
  let H := sheafDual K
  letI := canonical_line s dim
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 K :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (canonical_line s dim)
  let e : H ⊗ K ≅ SheafOfModules.unit X.ringCatSheaf :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatSheaf.2 K)
      (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatSheaf.2 K)
  exact (Stacks.SheafOfModules.picardClass_schemeTensor X H K _ _).symm.trans
    ((X.picardClass_eq_zero_iff _ _).2 ⟨e⟩)

set_option maxHeartbeats 500000 in
private theorem anticanonical_of_formula (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s]
    [Smooth s] (dy : topologicalKrullDim Y = 3) (f : X ⟶ Y)
    [IsProjectiveVariety k (f ≫ s)] [Smooth (f ≫ s)] (dx : topologicalKrullDim X = 3)
    (E : X.IdealSheafData) [IsEffectiveCartierDivisor E]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ divisorSheaf (E^2) ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (can : canonicalBundle (f ≫ s) ≅ (Scheme.Modules.pullback f).obj (canonicalBundle s) ⊗
      (divisorSheaf E ⊗ divisorSheaf E)) :
    Nonempty (M ≅ sheafDual (canonicalBundle (f ≫ s))) := by
  let H := sheafDual (canonicalBundle s)
  let K := canonicalBundle s
  let A := sheafDual (canonicalBundle (f ≫ s))
  let W := canonicalBundle (f ≫ s)
  let B := (Scheme.Modules.pullback f).obj H
  let Z := (Scheme.Modules.pullback f).obj K
  let D := divisorSheaf E
  let D₂ := divisorSheaf (E^2)
  letI := canonical_line s dy
  letI := canonical_line (f ≫ s) dx
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  letI := PanelG.threefoldAnticanonicalInvertible (f ≫ s) dx
  letI := isInvertible_pullbackObj f H
  letI := isInvertible_pullbackObj f K
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow inferInstance 2
  letI : Stacks.Ample.IsInvertibleModule X D₂ := Stacks.Divisors.isInvertible_divisorSheaf (E^2)
  have square : D ⊗ D ≅ D₂ := Stacks.Divisors.invertibleSheafSumIso E E ≪≫
    eqToIso (congrArg divisorSheaf (pow_two E).symm)
  have a : pointLineClass M + pointLineClass D₂ = pointLineClass B := add_class M D₂ B e
  have b : pointLineClass Z + pointLineClass D₂ = pointLineClass W :=
    add_class Z D₂ W (whiskerLeftIso Z square.symm ≪≫ can.symm)
  have c : pointLineClass B + pointLineClass Z = 0 := by
    have bh : pointLineClass B = pullbackPicardHom f (pointLineClass H) :=
      (pullbackPicardHom_picardClass f H _).symm
    have zk : pointLineClass Z = pullbackPicardHom f (pointLineClass K) :=
      (pullbackPicardHom_picardClass f K _).symm
    have pair : pointLineClass H + pointLineClass K = 0 := canonical_pair s dy
    rw [bh,zk,← map_add,pair,map_zero]
  have d : pointLineClass A + pointLineClass W = 0 := canonical_pair (f ≫ s) dx
  have r : pointLineClass M + pointLineClass W = 0 := by
    rw [← b,add_comm (pointLineClass Z),← add_assoc,a,c]
  have he : pointLineClass M = pointLineClass A := add_right_cancel (r.trans d.symm)
  exact (X.picardClass_eq_iff M A _ _).mp he

theorem ProjectionSystem.transport (q : X ⟶ Spec (.of k)) [IsProper q] (dx : topologicalKrullDim X = 3)
    {L M : X.Modules} [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X M]
    (e : L ≅ M) (h : ProjectionSystem q dx L n) : ProjectionSystem q dx M n := by
  obtain ⟨gen,vol,m,j,hj,bound,rank,tri,⟨pol⟩,full,no,bi⟩ := h
  letI := hj
  have gens : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
    have g := Stacks.ProductFamilyTwist.generatesStalks_congr e gen
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
    obtain ⟨t,ht⟩ := exists_mem_nvCover_of_generatesStalks _ g x
    exact ⟨e.hom.app ⊤ t,ht⟩
  have eq := intersectionNumber_eq_of_forall_iso k q (𝟙 X) 3 dx.le
    (fun _ => M) (fun _ => L) (fun _ => ⟨e.symm⟩)
  have r := (finrank_globalSectionsOverField k q M).trans
    ((finrank_cohomologyOverField_eq_of_iso k q e.symm 0).trans (finrank_globalSectionsOverField k q L).symm)
  exact ⟨gens,eq.trans vol,m,j,hj,bound,r.trans rank,tri,⟨pol ≪≫ e⟩,full,no,bi⟩

variable [IsAlgClosed k] [CharZero k]

/-- The ordinary point blowup is smooth projective and its residual
line of multiplicity two is intrinsically anticanonical. -/
theorem point_anticanonical (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]
    (M : (blowUp p.ker).Modules) [Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) :
    let f := blowUpToBase p.ker
    IsProjectiveVariety k (f ≫ s) ∧ Smooth (f ≫ s) ∧
      Nonempty (M ≅ sheafDual (canonicalBundle (f ≫ s))) := by
  obtain ⟨x,hx,eq⟩ := point_ideal p
  have data :
      let f := blowUpToBase p.ker
      let D := divisorSheaf (exceptionalIdeal p.ker)
      IsProjectiveVariety k (f ≫ s) ∧ Smooth (f ≫ s) ∧ topologicalKrullDim (blowUp p.ker) = 3 ∧
        Nonempty (canonicalBundle (f ≫ s) ≅ (Scheme.Modules.pullback f).obj (canonicalBundle s) ⊗
          (D ⊗ D)) := by
    rw [eq]
    exact pointBlowupCanonical s dim x hx
  obtain ⟨v,sm,dx,⟨can⟩⟩ := data
  letI := v
  letI := sm
  letI : IsEffectiveCartierDivisor (exceptionalIdeal p.ker) :=
    Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  exact ⟨v,sm,anticanonical_of_formula s dim (blowUpToBase p.ker) dx (exceptionalIdeal p.ker) M e can⟩

/-- The birational morphism is the complete anticanonical morphism
of a smooth projective blowup at an original-field point. -/
theorem exists_anticanonical_projection (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim (2 * (n : ℤ) + 8)) (large : 4 ≤ n) :
    ∃ p : Spec (.of k) ⟶ Y, p ≫ s = 𝟙 _ ∧ IsClosedImmersion p ∧ p.ker ≠ ⊥ ∧
      let f := blowUpToBase p.ker
      let q := f ≫ s
      ∃ (proj : IsProjectiveVariety k q) (sm : Smooth q) (d : topologicalKrullDim (blowUp p.ker) = 3),
        letI := proj
        letI := sm
        letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
        let A := sheafDual (canonicalBundle q)
        letI := PanelG.threefoldAnticanonicalInvertible q d
        Nonempty (A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
          (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s))) ∧
        ProjectionSystem q d A n := by
  obtain ⟨p,hp,cl,nz,M,hM,⟨e⟩,d,proper,h⟩ := exists_tangent_projection s dim v large
  letI := cl
  letI := hM
  obtain ⟨proj,sm,⟨a⟩⟩ := point_anticanonical s dim p M e
  letI := proj
  letI := sm
  letI : IsProper (blowUpToBase p.ker ≫ s) := proper
  letI := PanelG.threefoldAnticanonicalInvertible (blowUpToBase p.ker ≫ s) d
  exact ⟨p,hp,cl,nz,proj,sm,d,⟨whiskerRightIso a.symm _ ≪≫ e⟩,
    ProjectionSystem.transport (blowUpToBase p.ker ≫ s) d a h⟩

end FanoThreefolds.PanelE.GenusBound.Point
