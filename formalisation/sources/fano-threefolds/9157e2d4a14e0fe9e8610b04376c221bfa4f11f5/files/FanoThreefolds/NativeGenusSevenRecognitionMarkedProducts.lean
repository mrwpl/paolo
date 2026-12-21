import FanoThreefolds.NativeGenusSevenRecognitionGeometricMark
import FanoThreefolds.NativeGenusSevenRecognitionProjectedCoordinates
import FanoThreefolds.NativeGenusSevenRecognitionDoubleRank

/-! The fixed-exceptional multiplication identifies the full second-order
subspace, and compares the two systems of coordinates at the same centre. -/
open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusSevenRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance residualTupleTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

open GenusBound.GenericLine Stacks.ProjectiveChart Opposite
open PanelB.LinearSection (One)
open PanelG.RegularCut (cutTwist equationIdeal)

set_option maxHeartbeats 550000 in
private theorem residual_tuple [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+1))
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (nz : p.ker ≠ ⊥)
    (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a)
    (M : (blowUp p.ker).Modules) [Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) :
    letI := chartAlgebra j a
    let π := blowUpToBase p.ker
    let P := cutTwist j 1
    ∀ L : One k n →ₗ[k] chart j a, Function.Injective L →
      (∀ x, L x = normalized j a x.val) →
      ∃ (τ : M ⟶ (Scheme.Modules.pullback π).obj P)
        (B : globalSectionsOverField k (π ≫ s) M →ₗ[k] One k n),
        (∀ v, τ.app ⊤ v = pullbackGlobalSections π P (restrictForms j 1 (B v))) ∧
        Function.Injective (L.comp B) ∧
        ∀ z ∈ LinearMap.range L, z ∈ p.ker.ideal (affineChart j a) ^ 2 →
          z ∈ LinearMap.range (L.comp B) := by
  letI := chartAlgebra j a
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  intro f P L inj ev
  let E := exceptionalIdeal p.ker
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  obtain ⟨pol⟩ := comp.2.1
  letI iP : Stacks.Ample.IsInvertibleModule Y P := PanelG.RegularCut.cutTwistInvertible j 1
  let c : M ⊗ divisorSheaf (E^2) ≅ (Scheme.Modules.pullback f).obj P :=
    e ≪≫ (Scheme.Modules.pullback f).mapIso pol.symm
  obtain ⟨R,_,ir,_,acts,_⟩ := Ratio.lift_products s f P M (E^2) c
  obtain ⟨F,hF⟩ := forms_equiv s j comp P (Iso.refl _)
  let B := F.toLinearMap.comp R
  let τ := fixedResidualMultiply M (E^2) ≫ c.hom
  refine ⟨τ,B,?_,inj.comp (F.injective.comp ir),?_⟩
  · intro v
    have eq : (show Γ(P,⊤) from restrictForms j 1 (B v)) = (show Γ(P,⊤) from R v) :=
      hF (R v)
    exact ((acts v).symm.trans (pullbackGlobalSections_eq_pullbackSectionTop f P (R v)).symm).trans
      (congrArg (fun z : Γ(P,⊤) => pullbackGlobalSections f P z) eq.symm)
  · rintro _ ⟨x,rfl⟩ ord
    rw [ev] at ord
    have hx := hyperplane_power j a p inside 2 x ord
    let G := (Scheme.Modules.pullback f).obj P
    letI : Stacks.Ample.IsInvertibleModule _ G := isInvertible_pullbackObj f P
    let z : globalSectionsOverField k s P := F.symm x
    have val : (show Γ(P,⊤) from restrictForms j 1 x) = (show Γ(P,⊤) from z) := by
      have h := hF z
      rw [show F z = x from F.apply_symm_apply x] at h
      exact h
    have inc : zeroScheme (blowUp p.ker) G (pullbackGlobalSections f P z) ≤ E^2 := by
      refine (Stacks.Divisors.zeroScheme_pullback f P z).le.trans ?_
      have sub : zeroScheme Y P z ≤ p.ker ^ 2 :=
        (congrArg (zeroScheme Y P) val.symm).le.trans hx
      exact (Scheme.IdealSheafData.comap_mono f sub).trans_eq (Stacks.IdealSheaf.comap_pow _ _ _)
    obtain ⟨w,hw⟩ := (divide_cartier M G (E^2) c).2 _ inc
    have bij : Function.Bijective (recognitionRestriction s P f) :=
      Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f P
    have eq : R w = z := bij.1
      ((acts w).trans (hw.trans (pullbackGlobalSections_eq_pullbackSectionTop f P z)))
    refine ⟨w,?_⟩
    exact congrArg L ((congrArg F eq).trans (F.apply_symm_apply x))

private theorem cube_section_count (q : X ⟶ Spec (.of k)) [IsProper q]
    (d : topologicalKrullDim X = 3) (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    {t : X.picardGroup} (cls : pointLineClass M = t) (sec : sections q t = 5)
    (vol : picardIntersection k q (𝟙 _) 3 d.le ![t,t,t] = 4) :
    Module.finrank k (globalSectionsOverField k q M) = 5 ∧
    selfIntersectionNumber k q (𝟙 X) 3 d.le M = 4 := by
  have size : (Module.finrank k (globalSectionsOverField k q M) : ℤ) = 5 :=
    ((sections_global q M inferInstance).symm.trans (congrArg (sections q) cls)).trans sec
  have cubeM : cube q d (pointLineClass M) = selfIntersectionNumber k q (𝟙 X) 3 d.le M :=
    class_cube q d M
  have eq : (fun _ : Fin 3 => t) = ![t,t,t] := by funext i; fin_cases i <;> rfl
  refine ⟨by exact_mod_cast size,cubeM.symm.trans ?_⟩
  rw [cls,cube,eq]
  exact vol

private theorem finite_five {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    (h : Module.finrank K W = 5) : Module.Finite K W :=
  Module.finite_of_finrank_pos (show 0 < Module.finrank K W by rw [h]; decide)

set_option maxHeartbeats 600000 in
theorem center_cubics [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (v : AtVolume s dim 12)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 8)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 9) [Nonempty (subschemeChart j a)]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    (inside : ⊤ ≤ p ⁻¹ᵁ subschemeChart j a)
    (M : (blowUp p.ker).Modules) [Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M,⊤) → Γ(M,⊤))) :
    letI := chartAlgebra j a
    ∀ L : One k 8 →ₗ[k] chart j a, Function.Injective L →
      (∀ x, L x = normalized j a x.val) → ∀ ρ : chart j a →ₐ[k] k,
      p.ker.ideal (affineChart j a) = RingHom.ker ρ.toRingHom →
      Orders (LinearMap.range L) ρ →
      let U := orderSpace (LinearMap.range L) ρ 2
      15 ≤ Module.finrank k (U*U : Submodule k (chart j a)) →
        35 ≤ Module.finrank k (U^3 : Submodule k (chart j a)) := by
  letI := chartAlgebra j a
  intro L inj acts ρ ideal o U low
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  obtain ⟨proj,sm,⟨c⟩⟩ := point_anticanonical s dim p M e
  letI := proj
  letI := sm
  let π := blowUpToBase p.ker
  let q := π ≫ s
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsDominant π := (isBirational_blowUpToBase p.ker nz).isDominant
  letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
  have dx := (Section.blowup_dimension s p.ker nz).trans dim
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule _ A := PanelG.threefoldAnticanonicalInvertible q dx
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  let ce : A ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback π).obj (sheafDual (canonicalBundle s)) :=
    whiskerRightIso c.symm _ ≪≫ e
  have ga : GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) := generated_congr c gen
  obtain ⟨cls,_,_,cnt,_,vol⟩ := tangent_system s dim v p hp nz dx ce ga
  obtain ⟨count,cubeA⟩ := cube_section_count q dx A cls cnt vol
  obtain ⟨τ,B,translateA,ia,covers⟩ := residual_tuple s dim j comp a p nz inside A ce L inj acts
  rw [ideal] at covers
  have eq : U = LinearMap.range (L.comp B) := by
    letI := o.finite
    letI : Module.Finite k (globalSectionsOverField k q A) :=
      finite_five count
    letI : Module.Finite k (LinearMap.range (L.comp B)) := by infer_instance
    refine Submodule.eq_of_le_of_finrank_le (fun x hx => covers x hx.1 hx.2) ?_
    rw [LinearMap.finrank_range_of_inj ia,count,show Module.finrank k U = 5 from o.dim_second]
  rw [eq] at low ⊢
  exact projected_cubics s j comp a π dx A (Iso.refl _) count ga cubeA τ B translateA L acts ia low

set_option maxHeartbeats 500000 in
theorem intrinsic_frame [IsIntegral Y] (s : Y ⟶ Spec (.of k))
    [variety : IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim Y = 3)
    (v : AtVolume s dim 12)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 8)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin 9) [Nonempty (subschemeChart j a)] :
    letI := chartAlgebra j a
    ∃ (L : One k 8 →ₗ[k] chart j a) (ρ : chart j a →ₐ[k] k) (f : Frame ρ),
      Function.Injective L ∧ (∀ x, L x = normalized j a x.val) ∧
      Orders (LinearMap.range L) ρ ∧ FreeQuadrics (f.leading (LinearMap.range L) 2) ∧
      35 ≤ Module.finrank k ((orderSpace (LinearMap.range L) ρ 2)^3 :
        Submodule k (chart j a)) := by
  letI := chartAlgebra j a
  obtain ⟨L,ρ,inj,ev,o,⟨f⟩,⟨p,hp,cl,nz,inside,ideal,M,inv,⟨e⟩,gen⟩,F,van,avoid⟩ :=
    marked_chart_with_center s dim v j comp a
  have free := f.free_of_tangent L (PointProjAtlas.coordRatio j a)
    (fun x => (ev x).trans (evaluate_ratios j a x.val).symm) o a
    (normalized_self j a) F van avoid
  exact ⟨L,ρ,f,inj,ev,o,free,center_cubics s dim v j comp a p hp nz inside M e gen L inj ev ρ
    ideal o (f.double_products o free)⟩

end FanoThreefolds.PanelE.GenusSevenRecognition
