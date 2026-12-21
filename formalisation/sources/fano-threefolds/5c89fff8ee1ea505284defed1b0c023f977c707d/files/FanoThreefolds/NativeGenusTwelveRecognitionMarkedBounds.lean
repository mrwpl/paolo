import FanoThreefolds.NativeGenusBoundGeneratedMap
import FanoThreefolds.NativeGenusTwelveRecognitionTarget
import FanoThreefolds.NativeGenusBoundConicMembers
import FanoThreefolds.NativeGenusBoundPointCanonical
import FanoThreefolds.NativeGenusBoundPointJets

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom schemePullbackClass_comp)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition

open GenusBound GenusBound.Flag GenusBound.Point LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance pointSectionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {n : ℕ}

theorem generated_congr {N M : X.Modules} [Stacks.Ample.IsInvertibleModule X N]
    [Stacks.Ample.IsInvertibleModule X M] (e : N ≅ M)
    (gen : GeneratesStalks (id : Γ(N, ⊤) → Γ(N, ⊤))) :
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) := by
  have g := Stacks.ProductFamilyTwist.generatesStalks_congr e gen
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨t,ht⟩ := exists_mem_nvCover_of_generatesStalks _ g x
  exact ⟨e.hom.app ⊤ t,ht⟩

private theorem exceptional_surface (s : Y ⟶ Spec (.of k)) [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) :
    IsIntegral (exceptionalIdeal p.ker).subscheme ∧
      topologicalKrullDim (exceptionalIdeal p.ker).subscheme = 2 := by
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  letI : IsIntegral P := (plane_surface k).1.toIsVariety.toIsIntegral
  obtain ⟨e,_,_⟩ := exceptional_plane s p hp
  letI : Nonempty (exceptionalIdeal p.ker).subscheme := ⟨e.hom (Classical.arbitrary P)⟩
  exact ⟨isIntegral_of_isOpenImmersion e.inv,
    (IsHomeomorph.topologicalKrullDim_eq e.inv e.inv.homeomorph.isHomeomorph).trans
      (plane_surface k).2.2⟩

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1400000 in
theorem point_data (s : Y ⟶ Spec (.of k)) [variety : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 22)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3)
    (M : (blowUp p.ker).Modules) [hM : Stacks.Ample.IsInvertibleModule _ M]
    (e : M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) :
    let f := blowUpToBase p.ker
    let q := f ≫ s
    letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let B := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let D := picardClass (exceptionalIdeal p.ker)
    pointLineClass M = B - (2 : ℤ) • D ∧
    10 ≤ Module.finrank k (globalSectionsOverField k q M) ∧
    MMP.Mori.IsNef k q (picardRep (B - (2 : ℤ) • D)) ∧
    (∀ a b c d m r : ℤ, picardIntersection k q (𝟙 _) 3 dx.le
       ![a • B-b • D,c • B-d • D,m • B-r • D] = a*c*m*22 - b*d*r) ∧
    (∀ r : ℕ, sections q (B-(r : ℤ) • D-D) < sections q (B-(r : ℤ) • D) →
      GenusBound.Line.PrimeMember (blowUp p.ker) (B-(r : ℤ) • D)) ∧
    sections q (B - (2 : ℤ) • D) ≤ sections q (B - (3 : ℤ) • D) + 6 := by
  letI : IsIntegral Y := variety.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := variety.toIsVariety
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  let f := blowUpToBase p.ker
  let E := exceptionalIdeal p.ker
  let H := sheafDual (canonicalBundle s)
  letI invH : Stacks.Ample.IsInvertibleModule Y H := PanelG.threefoldAnticanonicalInvertible s dim
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase p.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal p.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase p.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI cart : IsEffectiveCartierDivisor E := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal p.ker
  letI : IsEffectiveCartierDivisor (E^2) := Stacks.Divisors.isEffectiveCartierDivisor_pow cart 2
  let h₁ := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf Y.ringCatIsSheaf H).2 invH
  let h₂ := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 hM
  let a := Y.picardClass H h₁
  let b := (blowUp p.ker).picardClass M h₂
  have cls : b = schemePullbackClassHom f a - (2 : ℤ) • picardClass E :=
    residual_class f E H M e
  have hv : selfIntersectionNumber k s (𝟙 Y) 3 dim.le H = 22 := v.2.2.2
  have rank : 10 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) M) := by
    have cost : sections s a ≤ sections (f ≫ s) b + 4 := by
      rw [cls]
      exact tangent_sections s p hp nz a
    have base : sections s a = (Module.finrank k (globalSectionsOverField k s H) : ℤ) :=
      sections_global s H h₁
    have top : sections (f ≫ s) b = (Module.finrank k (globalSectionsOverField k (f ≫ s) M) : ℤ) :=
      sections_global (f ≫ s) M h₂
    have number := anticanonicalVolume_eq_twice_sections_sub_six s dim H (Iso.refl H) v.1
    rw [base,top] at cost
    omega
  let q := f ≫ s
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  refine ⟨cls,rank,?_,?_,?_,?_⟩
  · let T := picardRep (schemePullbackClassHom f a - (2 : ℤ) • picardClass E)
    letI : Stacks.Ample.IsInvertibleModule (blowUp p.ker) T := isInvertible_picardRep _
    have eq : pointLineClass M = pointLineClass T := cls.trans (picardClass_picardRep _).symm
    obtain ⟨u⟩ := ((blowUp p.ker).picardClass_eq_iff M T _ _).mp eq
    exact Conic.generated_nef q T (generated_congr u gen)
  · intro a₁ b₁ c₁ d₁ m₁ r₁
    have vol : cube s dim a = 22 := (class_cube s dim H).trans hv
    exact (point_products s dim p hp nz dx a a₁ b₁ c₁ d₁ m₁ r₁).trans
      (by rw [vol])
  · obtain ⟨intE,dE⟩ := exceptional_surface s p hp
    letI := intE
    have di : topologicalKrullDim p.ker.subscheme ≤ 1 := by
      have upper := MMP.Mori.topologicalKrullDim_image_le s p
      have zero : topologicalKrullDim (Spec (.of k)) = 0 := topologicalKrullDim_eq_zero_of_subsingleton
      exact upper.trans (zero.le.trans (by decide))
    exact Conic.prime_at_conic_drop s dim v p.ker di dx dE
  · exact next_point_cost s p hp a 2

open DelPezzo (surfacePicardForm)

set_option maxHeartbeats 700000 in
/-- Restrict to an integral hyperplane curve on a prime surface. A positive
square on the surface ensures that the projected image is two-dimensional. -/
private theorem surface_bound (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3)
    (B : X.picardGroup) (mem : GenusBound.Line.PrimeMember X B)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle q)) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    let A := pointLineClass (sheafDual (canonicalBundle q))
    let P := picardIntersection k q (𝟙 X) 3 dx.le
    0 < P ![A,A,B] → P ![A,B,B] < P ![A,A,B] → 2 * sections q B ≤ P ![A,B,B] + 4 := by
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  intro A P pos lt
  obtain ⟨D,cart,intD,dd,cls⟩ := mem
  letI := cart
  letI := intD
  subst B
  let g := D.subschemeι ≫ j
  let s := D.subschemeι ≫ q
  let R := schemePullbackClassHom D.subschemeι
  letI : IsProper s := properCutProjection q D
  letI : IsProper g := properCutProjection j D
  have tri' : g ≫ projToSpecCoeff k n = s :=
    (Category.assoc _ _ _).trans (congrArg (D.subschemeι ≫ ·) tri)
  have cls' : schemePullbackClassHom j (pointLineClass (twistOne k n)) = A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j _ (sheafDual (canonicalBundle q)) _ _ pol
  have eq : schemePullbackClassHom g (pointLineClass (twistOne k n)) = R A :=
    (schemePullbackClass_comp D.subschemeι j (pointLineClass (twistOne k n))).symm.trans
      (congrArg R cls')
  have image : topologicalKrullDim g.image = 2 := by
    have upper := (MMP.Mori.topologicalKrullDim_image_le (projToSpecCoeff k n) g).trans_eq dd
    refine upper.eq_or_lt.resolve_right fun small => ?_
    have zero : surfacePicardForm s dd.le (R A) (R A) = 0 := by
      rw [← eq]
      exact square_zero_of_image_small s dd _ g tri' (twistOne k n) small
    have cut := Conic.integral_cartier_pair q dx D.subschemeι dd D D.ker_subschemeι A A
    exact pos.ne ((rotate_product q dx (picardClass D) A A).symm.trans
      (cut.trans zero)).symm
  exact Conic.strict_member_sections q dx D dd j tri pol image lt

set_option maxHeartbeats 950000 in
/-- The anticanonical surface bound successively excludes orders five and four,
then bounds the space of sections with a triple point by four. -/
theorem triple_point_bound (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : ∀ a b c e m r : ℤ,
      picardIntersection k q (𝟙 X) 3 dx.le ![a • H-b • E,c • H-e • E,m • H-r • E] =
        a*c*m*22 - b*e*r)
    (drop : ∀ r : ℕ, sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) →
      GenusBound.Line.PrimeMember X (H-(r : ℤ) • E))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k n = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k n) ≅ sheafDual (canonicalBundle q))
    (nef : MMP.Mori.IsNef k q (picardRep (H-(2 : ℤ) • E))) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    pointLineClass (sheafDual (canonicalBundle q)) = H-(2 : ℤ) • E →
    sections q (H-(4 : ℤ) • E) ≤ 0 ∧ sections q (H-(3 : ℤ) • E) ≤ 4 := by
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  intro cls
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have product (b e r : ℤ) : P ![H-b • E,H-e • E,H-r • E] = 22 - b*e*r := by
    have pin (u : ℤ) : H - u • E = (1 : ℤ) • H - u • E :=
      congrArg (· - u • E) (one_smul ℤ H).symm
    refine Eq.trans (congrArg (fun t => P ![t,H-e • E,H-r • E]) (pin b)) ?_
    refine Eq.trans (congrArg₂ (fun t u => P ![(1 : ℤ) • H-b • E,t,u]) (pin e) (pin r)) ?_
    exact (cub 1 b 1 e 1 r).trans (by ring)
  have sixth : sections q (H-(6 : ℤ) • E) ≤ 0 := by
    by_contra! eff
    have h := nef_square_effective q vx dx _ _ eff nef
    exact (by decide : ¬ (0 : ℤ) ≤ 22 - 6*2*2) (h.trans_eq (product 6 2 2))
  have fifth : sections q (H-(5 : ℤ) • E) ≤ 0 := by
    by_contra! pos
    have eq : H-(5 : ℤ) • E-E = H-(6 : ℤ) • E := by
      rw [show (6 : ℤ) = 5 + 1 by decide,add_smul,one_smul,← sub_sub]
    have prm : GenusBound.Line.PrimeMember X (H-(5 : ℤ) • E) :=
      drop 5 (by
        change sections q (H-(5 : ℤ) • E-E) < sections q (H-(5 : ℤ) • E)
        rw [eq]
        exact sixth.trans_lt pos)
    let A := pointLineClass (sheafDual (canonicalBundle q))
    have b : 0 < P ![A,A,(H-(5 : ℤ) • E)] →
        P ![A,(H-(5 : ℤ) • E),(H-(5 : ℤ) • E)] < P ![A,A,(H-(5 : ℤ) • E)] →
        2 * sections q (H-(5 : ℤ) • E) ≤ P ![A,(H-(5 : ℤ) • E),(H-(5 : ℤ) • E)] + 4 :=
      surface_bound q dx _ prm j tri pol
    rw [show A = H-(2 : ℤ) • E from cls,product 2 2 5,product 2 5 5] at b
    have bad := b (by decide) (by decide)
    omega
  have fourth : sections q (H-(4 : ℤ) • E) ≤ 0 := by
    by_contra! pos
    have eq : H-(4 : ℤ) • E-E = H-(5 : ℤ) • E := by
      rw [show (5 : ℤ) = 4 + 1 by decide,add_smul,one_smul,← sub_sub]
    have prm : GenusBound.Line.PrimeMember X (H-(4 : ℤ) • E) :=
      drop 4 (by
        change sections q (H-(4 : ℤ) • E-E) < sections q (H-(4 : ℤ) • E)
        rw [eq]
        exact fifth.trans_lt pos)
    let A := pointLineClass (sheafDual (canonicalBundle q))
    have b : 0 < P ![A,A,(H-(4 : ℤ) • E)] →
        P ![A,(H-(4 : ℤ) • E),(H-(4 : ℤ) • E)] < P ![A,A,(H-(4 : ℤ) • E)] →
        2 * sections q (H-(4 : ℤ) • E) ≤ P ![A,(H-(4 : ℤ) • E),(H-(4 : ℤ) • E)] + 4 :=
      surface_bound q dx _ prm j tri pol
    rw [show A = H-(2 : ℤ) • E from cls,product 2 2 4,product 2 4 4] at b
    have bad := b (by decide) (by decide)
    omega
  refine ⟨fourth, ?_⟩
  by_contra! pos
  have eq : H-(3 : ℤ) • E-E = H-(4 : ℤ) • E := by
    rw [show (4 : ℤ) = 3 + 1 by decide,add_smul,one_smul,← sub_sub]
  have prm : GenusBound.Line.PrimeMember X (H-(3 : ℤ) • E) :=
    drop 3 (by
      change sections q (H-(3 : ℤ) • E-E) < sections q (H-(3 : ℤ) • E)
      rw [eq]
      omega)
  let A := pointLineClass (sheafDual (canonicalBundle q))
  have b : 0 < P ![A,A,(H-(3 : ℤ) • E)] →
      P ![A,(H-(3 : ℤ) • E),(H-(3 : ℤ) • E)] < P ![A,A,(H-(3 : ℤ) • E)] →
      2 * sections q (H-(3 : ℤ) • E) ≤ P ![A,(H-(3 : ℤ) • E),(H-(3 : ℤ) • E)] + 4 :=
    surface_bound q dx _ prm j tri pol
  rw [show A = H-(2 : ℤ) • E from cls,product 2 2 3,product 2 3 3] at b
  have bound := b (by decide) (by decide)
  omega

set_option maxHeartbeats 1200000 in
theorem tangent_counts (q : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k q]
    [Smooth q] [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : ∀ a b c e m r : ℤ,
      picardIntersection k q (𝟙 X) 3 dx.le ![a • H-b • E,c • H-e • E,m • H-r • E] =
        a*c*m*22 - b*e*r)
    (drop : ∀ r : ℕ, sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) →
      GenusBound.Line.PrimeMember X (H-(r : ℤ) • E))
    (cost : sections q (H-(2 : ℤ) • E) ≤ sections q (H-(3 : ℤ) • E) + 6)
    (nef : MMP.Mori.IsNef k q (picardRep (H-(2 : ℤ) • E))) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    let M := sheafDual (canonicalBundle q)
    pointLineClass M = H-(2 : ℤ) • E →
    10 ≤ Module.finrank k (globalSectionsOverField k q M) →
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) →
    sections q (H-(4 : ℤ) • E) ≤ 0 ∧ sections q (H-(3 : ℤ) • E) = 4 ∧
    sections q (H-(2 : ℤ) • E) = 10 ∧
    Module.finrank k (globalSectionsOverField k q M) = 10 ∧
    picardIntersection k q (𝟙 X) 3 dx.le ![pointLineClass M,pointLineClass M,pointLineClass M] = 14 := by
  letI inv := PanelG.threefoldAnticanonicalInvertible q dx
  intro M cls sz gen
  let r := Module.finrank k (globalSectionsOverField k q M)
  obtain ⟨j,hj,tri,⟨pol⟩,_⟩ := generated_map q M (r-1) (by unfold r; omega) gen
  letI := hj
  obtain ⟨zero4,stop⟩ := triple_point_bound q dx H E cub drop j tri pol nef cls
  have rank : sections q (H-(2 : ℤ) • E) =
      (Module.finrank k (globalSectionsOverField k q M) : ℤ) := by
    rw [← cls]
    exact sections_global q M
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 inv)
  refine ⟨zero4,by omega, by omega, by omega, ?_⟩
  have one : pointLineClass M = (1 : ℤ) • H - (2 : ℤ) • E :=
    cls.trans (congrArg (· - (2 : ℤ) • E) (one_smul ℤ H).symm)
  rw [one]
  exact (cub 1 2 1 2 1 2).trans (by decide)

set_option maxHeartbeats 850000 in
theorem tangent_system (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s]
    [Smooth s] (dim : topologicalKrullDim Y = 3) (v : AtVolume s dim 22)
    (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥)
    [vx : IsProjectiveVariety k (blowUpToBase p.ker ≫ s)] [Smooth (blowUpToBase p.ker ≫ s)]
    (dx : topologicalKrullDim (blowUp p.ker) = 3) :
    let q := blowUpToBase p.ker ≫ s
    letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
    let M := sheafDual (canonicalBundle q)
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    letI := PanelG.threefoldAnticanonicalInvertible s dim
    let h := pointLineClass (sheafDual (canonicalBundle s))
    let t := markedClass p h 1 2
    (M ⊗ divisorSheaf ((exceptionalIdeal p.ker)^2) ≅
      (Scheme.Modules.pullback (blowUpToBase p.ker)).obj (sheafDual (canonicalBundle s))) →
    GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤)) →
    pointLineClass M = t ∧ sections q (markedClass p h 1 4) ≤ 0 ∧
    sections q (markedClass p h 1 3) = 4 ∧ sections q t = 10 ∧
    picardIntersection k q (𝟙 _) 3 dx.le ![t,t,t] = 14 := by
  intro q M
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  letI := PanelG.threefoldAnticanonicalInvertible s dim
  intro h t e gen
  let b := schemePullbackClassHom (blowUpToBase p.ker) h
  let d := picardClass (exceptionalIdeal p.ker)
  have mark (r : ℤ) : markedClass p h 1 r = b-r • d :=
    congrArg (· - r • d) (one_smul ℤ b)
  obtain ⟨cls,lower,nef,prod,drop,cost⟩ := point_data s dim v p hp nz dx M e gen
  obtain ⟨zero4,z,sz,_,cube⟩ := tangent_counts q dx b d prod drop cost nef cls lower gen
  have ct : pointLineClass M = t := cls.trans (mark 2).symm
  rw [ct] at cube
  exact ⟨ct,le_trans (congrArg (sections q) (mark 4)).le zero4,
    (congrArg (sections q) (mark 3)).trans z,(congrArg (sections q) (mark 2)).trans sz,cube⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition
