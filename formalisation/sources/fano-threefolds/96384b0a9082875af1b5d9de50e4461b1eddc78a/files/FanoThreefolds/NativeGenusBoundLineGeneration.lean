import FanoThreefolds.NativeGenusBoundLinearCurve
import FanoThreefolds.NativeGenusBoundConicProjection

/-! Projection from an anticanonical line. Pulling back the exact
linear base ideal and dividing by the exceptional divisor generates
the anticanonical sheaf of the smooth blowup. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.ProjectiveFromSections (GeneratesStalks exists_mem_nvCover_of_generatesStalks)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line
open Flag Point GenericLine LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance lineGenTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y C : Scheme.{u}} {n : ℕ}

set_option maxHeartbeats 450000 in
/-- Every section vanishing along the centre defines a section after
subtracting the exceptional divisor. This estimate works without a
trivialization of the conormal bundle. -/
theorem centre_cost (s : Y ⟶ Spec (.of k)) [IsProper s]
    (i : C ⟶ Y) [IsClosedImmersion i] (f : X ⟶ Y) [IsProper f] [IsIso f.c]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] (eq : i.ker.comap f = D)
    (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj H) :
    Module.finrank k (globalSectionsOverField k s H) ≤
      Module.finrank k (globalSectionsOverField k (f ≫ s) M) +
        Module.finrank k (globalSectionsOverField k (i ≫ s) ((Scheme.Modules.pullback i).obj H)) := by
  let G := (Scheme.Modules.pullback f).obj H
  let P := (Scheme.Modules.pullback i).obj H
  letI : Stacks.Ample.IsInvertibleModule X G := isInvertible_pullbackObj f H
  letI : Stacks.Ample.IsInvertibleModule C P := isInvertible_pullbackObj i H
  letI : H.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k s H
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (f ≫ s) M
  letI : P.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (i ≫ s) P
  letI := recognitionSectionsFinite s H
  letI := recognitionSectionsFinite (f ≫ s) M
  letI := recognitionSectionsFinite (i ≫ s) P
  let R := recognitionRestriction s H i
  let B := recognitionRestriction s H f
  have bij : Function.Bijective B := Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c f H
  let A := B.comp (LinearMap.ker R).subtype
  have inj : Function.Injective A := bij.1.comp (LinearMap.ker R).subtype_injective
  let F := (globalSectionsOverFieldMap k (f ≫ s) (fixedResidualMultiply M D ≫ e.hom)).hom
  have inc : LinearMap.range A ≤ LinearMap.range F := by
    rintro _ ⟨x,rfl⟩
    have van : R x.val = 0 := LinearMap.mem_ker.mp x.property
    have v : pullbackGlobalSections i H x.val = 0 :=
      (pullbackGlobalSections_eq_pullbackSectionTop i H x.val).trans van
    have mem := (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme Y H x.val i).mp v
    rw [factorsThrough_ideal_iff_ideal_le_ker] at mem
    have le : zeroScheme X G (pullbackGlobalSections f H x.val) ≤ D :=
      (Stacks.Divisors.zeroScheme_pullback f H x.val).le.trans
        ((Scheme.IdealSheafData.comap_mono f mem).trans eq.le)
    obtain ⟨z,hz⟩ := (divide_cartier M G D e).2 _ le
    exact ⟨z,hz.trans (pullbackGlobalSections_eq_pullbackSectionTop f H x.val)⟩
  have ker : Module.finrank k (LinearMap.ker R) ≤
      Module.finrank k (globalSectionsOverField k (f ≫ s) M) :=
    (LinearMap.finrank_range_of_inj inj).ge.trans ((Submodule.finrank_mono inc).trans F.finrank_range_le)
  have im : Module.finrank k (LinearMap.range R) ≤
      Module.finrank k (globalSectionsOverField k (i ≫ s) P) := (LinearMap.range R).finrank_le
  exact R.finrank_range_add_finrank_ker.ge.trans
    ((add_le_add im ker).trans_eq (add_comm _ _))

private theorem transfer_generation {M A : X.Modules} [Stacks.Ample.IsInvertibleModule X M]
    [Stacks.Ample.IsInvertibleModule X A] (e : M ≅ A)
    (gen : GeneratesStalks (id : Γ(M, ⊤) → Γ(M, ⊤))) :
    GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) := by
  have g := Stacks.ProductFamilyTwist.generatesStalks_congr e gen
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨t,ht⟩ := exists_mem_nvCover_of_generatesStalks _ g x
  exact ⟨e.hom.app ⊤ t,ht⟩

/-- The complete anticanonical morphism, retaining both the lower
bound on the rank and absence of a relation of rank at most four. -/
def Generated (q : X ⟶ Spec (.of k)) (A : X.Modules) (n : ℕ) : Prop :=
  GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) ∧
    ∃ (m : ℕ) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (m+6))),
      IsProper j ∧ n+2 ≤ m+4 ∧ Module.finrank k (globalSectionsOverField k q A) = m+7 ∧
      j ≫ projToSpecCoeff k (m+6) = q ∧ Nonempty (PanelG.RegularCut.cutTwist j 1 ≅ A) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k (m+6)) 1)) ∧
      NoTwoProducts j

def LineBlowup (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (I : Y.IdealSheafData) (n : ℕ) : Prop :=
  let f := blowUpToBase I
  let q := f ≫ s
  let D := exceptionalIdeal I
  letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let L := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  let H := schemePullbackClassHom f (pointLineClass L)
  I ≠ ⊥ ∧ ∃ (proj : IsProjectiveVariety k q) (sm : Smooth q)
      (dx : topologicalKrullDim (blowUp I) = 3),
    letI := proj
    letI := sm
    let A := sheafDual (canonicalBundle q)
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    pointLineClass A = H - picardClass D ∧
    Nonempty (A ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj L) ∧
    Generated q A n

variable [IsAlgClosed k] [CharZero k]

theorem Generated.birational_of_cube [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (dx : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] (g : Generated q A n)
    (vol : selfIntersectionNumber k q (𝟙 X) 3 dx.le A = 2 * ((n+2 : ℕ) : ℤ)) :
    ProjectionSystem q dx A (n+2) := by
  obtain ⟨gen,m,j,hj,bound,count,tri,⟨pol⟩,full,no⟩ := g
  letI := hj
  have bi := birational_small_cube (m := m) q dx A vol (by omega) (by omega)
    j tri pol full.1 no
  exact ⟨gen,vol,m,j,hj,bound,count,tri,⟨pol⟩,full,no,bi⟩

private theorem rank_line (s : Y ⟶ Spec (.of k)) [IsProper s]
    (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = projToSpecCoeff k 1) (H : Y.Modules) [Stacks.Ample.IsInvertibleModule Y H]
    (pol : (Scheme.Modules.pullback i).obj H ≅ twistingSheaf (polyGrading k 1) 1) :
    Module.finrank k (globalSectionsOverField k (i ≫ s) ((Scheme.Modules.pullback i).obj H)) ≤ 2 := by
  rw [tri]
  let T := AlgebraicGeometry.Proj (polyGrading k 1)
  let t := projToSpecCoeff k 1
  let L : T.Modules := twistingSheaf (polyGrading k 1) 1
  letI : Stacks.Ample.IsInvertibleModule T L := PanelG.RegularCut.cutBaseInvertible k 1 1
  letI : IsIntegral T := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  let d : topologicalKrullDim T = 1 := PanelG.RegularCut.polynomialProj_dimension k 1
  have degree : invertibleCurveDegree k t d.le L = 1 := Conic.line_degree k
  have bound := curve_bound t d L (by rw [degree]; decide)
  rw [degree] at bound
  refine ((finrank_globalSectionsOverField k t ((Scheme.Modules.pullback i).obj H)).trans
    (finrank_cohomologyOverField_eq_of_iso k t pol 0)).le.trans ?_
  change Module.finrank k (cohomologyOverField k t L 0) ≤ 2
  omega

set_option maxHeartbeats 500000 in
private theorem full_projection [IsIntegral X]
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (f : X ⟶ Y) [IsProper f] [Surjective f] [IsIso f.c]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (e : A ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj (sheafDual (canonicalBundle s)))
    (gen : GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)))
    (rank : n+5 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) A)) :
    Generated (f ≫ s) A n := by
  let m := Module.finrank k (globalSectionsOverField k (f ≫ s) A) - 7
  have count : Module.finrank k (globalSectionsOverField k (f ≫ s) A) = m+7 := by
    unfold m
    omega
  obtain ⟨j,hj,tri,⟨pol⟩,full⟩ := generated_map (f ≫ s) A (m+6) count gen
  letI := hj
  have no : NoTwoProducts j := residual_no_two_products s dy v f D j tri
    (whiskerRightIso pol (divisorSheaf D) ≪≫ e) full.1
  exact ⟨gen,m,j,hj,by omega,count,tri,⟨pol⟩,full,no⟩

set_option maxHeartbeats 800000 in
theorem line_blowup_generation (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (n+6))) (comp : CompletePolarization s j)
    (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = projToSpecCoeff k 1)
    (pol : (Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
      twistingSheaf (polyGrading k 1) 1)
    {r : ℕ} (B : Fin r → polyGrading k (n+6) 1) (ker : i.ker = hyperplaneSystem j B) :
    LineBlowup s dy i.ker n := by
  letI := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : Smooth (i ≫ s) := by rw [tri]; exact Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 1
  have dc : topologicalKrullDim (AlgebraicGeometry.Proj (polyGrading k 1)) = 1 :=
    PanelG.RegularCut.polynomialProj_dimension k 1
  obtain ⟨nz,vx,sm,dx,clsA⟩ := Conic.curve_blowup_anticanonical s dy i dc
  let f := blowUpToBase i.ker
  let q := f ≫ s
  let D := exceptionalIdeal i.ker
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := ⟨⟩
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp i.ker) := isIntegral_blowUp i.ker nz
  letI : IsProper f := inferInstanceAs (IsProper (blowUpToBase i.ker))
  letI : IsIso f.c := isIso_c_blowUpToBase_of_isNormal i.ker nz
  letI : IsDominant f := (isBirational_blowUpToBase i.ker nz).isDominant
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let L := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A := PanelG.threefoldAnticanonicalInvertible q dx
  let H := schemePullbackClassHom f (pointLineClass L)
  have eqI : (hyperplaneSystem j B).comap f = D :=
    congrArg (fun J : Y.IdealSheafData => J.comap f) ker.symm
  obtain ⟨M,hM,⟨e⟩,gen⟩ := hyperplane_residual j L comp.2.1.some f D B eqI
  letI := hM
  have clsM : pointLineClass M = H - picardClass D := Conic.single_class f D L M e
  change pointLineClass A = H - picardClass D at clsA
  obtain ⟨a⟩ := ((blowUp i.ker).picardClass_eq_iff M A _ _).mp (clsM.trans clsA.symm)
  let cmp : A ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj L :=
    whiskerRightIso a.symm (divisorSheaf D) ≪≫ e
  have rank : n+5 ≤ Module.finrank k (globalSectionsOverField k q A) := by
    have cost := centre_cost s i f D rfl L A cmp
    have low := rank_line s i tri L pol
    have count := anticanonicalVolume_eq_twice_sections_sub_six s dy L (Iso.refl L) v.1
    have vol : selfIntersectionNumber k s (𝟙 Y) 3 dy.le L = 2*(n : ℤ)+8 := v.2.2.2
    change n+5 ≤ Module.finrank k (globalSectionsOverField k (f ≫ s) A)
    omega
  exact ⟨nz,vx,sm,dx,clsA,⟨cmp⟩,full_projection s dy v large f D A cmp
    (transfer_generation a gen) rank⟩

/-- Uniform projection from the actual degree-one witness. -/
theorem project_from_line (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (line : letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
            letI := PanelG.threefoldAnticanonicalInvertible s dy
            Conic.HasLine s (sheafDual (canonicalBundle s))) :
    ∃ (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y), IsClosedImmersion i ∧
      i ≫ s = projToSpecCoeff k 1 ∧
      Nonempty ((Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
        twistingSheaf (polyGrading k 1) 1) ∧ LineBlowup s dy i.ker n := by
  let L := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  obtain ⟨j,hj,comp⟩ := embedded_at_volume s dy n v
  letI := hj
  obtain ⟨D,d,int,deg⟩ := line
  letI := int
  obtain ⟨i,hi,cl,tri,⟨pol⟩,_,B,_,ker⟩ := linear_curve s L j (by omega) comp.1 comp.2.1.some D d deg
  letI := hi
  exact ⟨i,hi,tri,⟨pol⟩,line_blowup_generation s dy v large j comp i tri pol B (cl.trans ker)⟩

end FanoThreefolds.PanelE.GenusBound.Line
