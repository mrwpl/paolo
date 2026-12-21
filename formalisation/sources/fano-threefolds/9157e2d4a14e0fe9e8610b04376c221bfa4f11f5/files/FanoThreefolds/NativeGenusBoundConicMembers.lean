import FanoThreefolds.NativeGenusBoundConicSurjective
import FanoThreefolds.NativeGenusBoundLineMembers

/-! Higher multiplicities along the centre of a conic projection.
Here n counts sections of the double-conic system. The original cube
is 2n+12, so the projection has parameter n+2. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point LowGenus
open Line (PrimeMember)

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance conicMembersTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} {m n : ℕ}

set_option maxHeartbeats 550000 in
theorem prime_at_conic_drop
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {v : ℤ} (vol : AtVolume s dy v)
    (I : Y.IdealSheafData) (di : topologicalKrullDim I.subscheme ≤ 1)
    [IsIntegral (blowUp I)] [IsIso (blowUpToBase I).c]
    [Smooth (blowUpToBase I ≫ s)] [IsProper (blowUpToBase I ≫ s)]
    (dx : topologicalKrullDim (blowUp I) = 3) [IsIntegral (exceptionalIdeal I).subscheme]
    (de : topologicalKrullDim (exceptionalIdeal I).subscheme = 2) (r : ℕ) :
    let f := blowUpToBase I
    let q := f ≫ s
    let J := exceptionalIdeal I
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let E := picardClass J
    sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) →
      PrimeMember (blowUp I) (H-(r : ℤ) • E) := by
  intro f q J H E drop
  let L := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let M := picardRep (H-(r : ℤ) • E)
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) M := isInvertible_picardRep _
  have cl : pointLineClass M = H-(r : ℤ) • E := picardClass_picardRep _
  rw [← cl] at drop
  let R := recognitionRestriction q M J.subschemeι
  have lower := Conic.restriction_rank q M J
  change sections q (pointLineClass M - picardClass J) < sections q (pointLineClass M) at drop
  have pos : 0 < Module.finrank k (LinearMap.range R) := by unfold R; omega
  letI : Nontrivial (LinearMap.range R) := Module.nontrivial_of_finrank_pos (R := k) pos
  obtain ⟨w,nw⟩ := exists_ne (0 : LinearMap.range R)
  obtain ⟨t,ht⟩ := w.property
  have ne : R t ≠ 0 := fun h => nw (Subtype.ext (ht.symm.trans h))
  have nt : t ≠ 0 := fun zero => ne ((congrArg R zero).trans (map_zero R))
  have live : pullbackGlobalSections J.subschemeι M t ≠ 0 :=
    (pullbackGlobalSections_eq_pullbackSectionTop J.subschemeι M t).trans_ne ne
  obtain ⟨e⟩ := Conic.residual_iso f J L r M cl
  let a := Stacks.SheafOfModules.sectionsOfTop M t
  have val : a.eval (op ⊤) = t := Stacks.SheafOfModules.sectionsOfTop_eval_top M t
  let D := zeroScheme (blowUp I) M (a.eval (op ⊤))
  have na := val.trans_ne nt
  letI cart : IsEffectiveCartierDivisor D := isEffectiveCartierDivisor_zeroScheme_of_ne_zero M _ na
  have reg := isRegularSection_of_eval_top_ne_zero M a na
  have dClass : picardClass D = pointLineClass M := ((blowUp I).picardClass_eq_iff _ _ _ _).2
    ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection M a reg).symm⟩
  have visible : pullbackGlobalSections J.subschemeι M (a.eval (op ⊤)) ≠ 0 := by rw [val]; exact live
  obtain ⟨intD,dimD⟩ := Conic.strict_prime s dy vol I di dx de M r e _ na visible
  exact ⟨D,cart,intD,dimD,dClass.trans cl⟩


set_option maxHeartbeats 450000 in
private theorem order_bound (q : X ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : Cubics q dx H E (2*((n+2 : ℕ) : ℤ)+8))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k m) ≅ sheafDual (canonicalBundle q))
    (nd : NoSurfaceDrop j) (r : ℕ) (hr : 3 ≤ r)
    (member : PrimeMember X (H-(r : ℤ) • E)) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    pointLineClass (sheafDual (canonicalBundle q)) = H-E →
      sections q (H-(r : ℤ) • E) ≤ (n : ℤ)-7 := by
  intro cls
  obtain ⟨D,cart,int,dd,ord⟩ := member
  letI := cart
  letI := int
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  let A := pointLineClass (sheafDual (canonicalBundle q))
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have up : P ![A,picardClass D,picardClass D] < P ![A,A,picardClass D] →
      2 * sections q (picardClass D) ≤ P ![A,picardClass D,picardClass D] + 4 :=
    strict_member_sections q dx D dd j tri pol (nd D.subscheme D.subschemeι dd)
  change A = H-E at cls
  rw [cls,ord] at up
  have three : 3 ≤ (r : ℤ) := by omega
  have b := up (cub.strict_restriction r (by omega))
  have mixed : P ![H-E,H-(r : ℤ) • E,H-(r : ℤ) • E] =
      2*((n+2 : ℕ) : ℤ)+8-4*r-2*(r : ℤ)^2 := (cub.residual r).2.1
  rw [mixed,Nat.cast_add,Nat.cast_ofNat] at b
  nlinarith [sq_nonneg ((r : ℤ)-3)]

private theorem third_bound [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (vx : IsProjectiveVariety k q) (dx : topologicalKrullDim X = 3)
    (H E : X.picardGroup) {v : ℤ} (cub : Cubics q dx H E v)
    (nef : MMP.Mori.IsNef k q (picardRep (H-E)))
    (strict : ∀ r : ℕ, 3 ≤ r →
      sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) →
      sections q (H-(r : ℤ) • E) ≤ (n : ℤ)-7) :
    sections q (H-(3 : ℤ) • E) ≤ max 0 ((n : ℤ)-7) := by
  classical
  let a : ℕ → ℤ := fun r => sections q (H-(r : ℤ) • E)
  by_cases pos : 0 < a 3
  · let P : ℕ → Prop := fun r => a 3 ≤ a r
    have cap (r : ℕ) (hr : P r) : r ≤ v.toNat := by
      have eff : 0 < sections q (H-(r : ℤ) • E) := pos.trans_le hr
      have nn := nef_square_effective q vx dx _ _ eff nef
      have rot := rotate_product q dx (H-(r : ℤ) • E) (H-E) (H-E)
      have bound : 0 ≤ v-2-4*(r : ℤ) := nn.trans_eq (rot.trans (cub.residual r).1)
      omega
    let r := Nat.findGreatest P v.toNat
    have yes : P 3 := le_rfl
    have high : 3 ≤ r := Nat.le_findGreatest (cap 3 yes) yes
    have keep : a 3 ≤ a r := Nat.findGreatest_spec (cap 3 yes) yes
    have drop : a (r+1) < a r := by
      by_contra! ge
      have step : P (r+1) := keep.trans ge
      exact Nat.findGreatest_is_greatest (show Nat.findGreatest P v.toNat < r+1 from Nat.lt_succ_self r)
        (cap (r+1) step) step
    unfold a at drop
    rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,← sub_sub] at drop
    have h := keep.trans (strict r high drop)
    norm_num [a] at h
    exact h.trans (le_max_right _ _)
  · have neg : a 3 ≤ 0 := le_of_not_gt pos
    norm_num [a] at neg
    exact neg.trans (le_max_left _ _)

set_option maxHeartbeats 650000 in
theorem ConicProjection.members
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*((n+2 : ℕ) : ℤ)+8)) (large : 6 ≤ n)
    (I : Y.IdealSheafData) (di : topologicalKrullDim I.subscheme ≤ 1)
    (h : ConicProjection s dy I (n+2))
    (j : blowUp I ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = blowUpToBase I ≫ s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k m) ≅
      sheafDual (canonicalBundle (blowUpToBase I ≫ s))) (nd : NoSurfaceDrop j) :
    let f := blowUpToBase I
    let q := f ≫ s
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let E := picardClass (exceptionalIdeal I)
    sections q (H-(2 : ℤ) • E) = (n : ℤ) ∧ PrimeMember (blowUp I) (H-(2 : ℤ) • E) ∧
      sections q (H-(3 : ℤ) • E) ≤ max 0 ((n : ℤ)-7) := by
  intro f q H E
  have size : sections q (H-(2 : ℤ) • E) = (n : ℤ) :=
    (ConicProjection.full_restriction s dy v (by omega) I di h).2.1.trans (by omega)
  obtain ⟨nz,vx,sm,dx,cls,_,data,cub,_,_,sys⟩ := h
  let J := exceptionalIdeal I
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp I) := vx.toIsVariety.toIsIntegral
  letI : IsIso (blowUpToBase I).c := isIso_c_blowUpToBase_of_isNormal I nz
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule (blowUp I) A := PanelG.threefoldAnticanonicalInvertible q dx
  have nef : MMP.Mori.IsNef k q (picardRep (H-E)) := by
    let T := picardRep (H-E)
    letI : Stacks.Ample.IsInvertibleModule (blowUp I) T := isInvertible_picardRep _
    have eq : pointLineClass A = pointLineClass T := cls.trans (picardClass_picardRep _).symm
    obtain ⟨e⟩ := ((blowUp I).picardClass_eq_iff A T _ _).mp eq
    exact generated_nef q T (ProjectionSystem.transport q dx e sys).1
  obtain ⟨surf,_⟩ := data
  letI : IsIntegral (exceptionalIdeal I).subscheme := surf.1.toIsVariety.toIsIntegral
  have prime := prime_at_conic_drop s dy v I di dx surf.2.2
  have third := third_bound (n:=n) q vx dx H E cub nef fun r hr drop =>
    order_bound (n:=n) q dx H E cub j tri pol nd r hr (prime r drop) cls
  have gap : sections q (H-(2 : ℤ) • E-E) < sections q (H-(2 : ℤ) • E) := by
    have eq : H-(2 : ℤ) • E-E = H-(3 : ℤ) • E := by module
    rw [eq]
    omega
  exact ⟨size,prime 2 (by norm_num; exact gap),third⟩

end FanoThreefolds.PanelE.GenusBound.Conic
