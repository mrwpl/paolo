import FanoThreefolds.NativeGenusBoundLineSmall
import FanoThreefolds.NativeGenusBoundConicMaximal

/-! Strict prime divisors and section bounds for higher vanishing
orders along an actual line. In particular a hyperplane of order at
least three cannot occur when the original cube is twenty. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line
open Flag Point LowGenus

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
@[instance_reducible] noncomputable local instance lineMembersTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {m n : ℕ}

theorem LineCubics.residual {q : X ⟶ Spec (.of k)} [IsProper q]
    {dx : topologicalKrullDim X = 3} {H E : X.picardGroup} {v : ℤ}
    (h : LineCubics q dx H E v) (r : ℤ) :
    let P := picardIntersection k q (𝟙 X) 3 dx.le
    let A := H-E
    let M := H-r • E
    P ![A,A,M] = v-1-3*r ∧ P ![A,M,M] = v-2*r*(r+1) := by
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have ea : H-E = (1 : ℤ) • H - (1 : ℤ) • E :=
    congrArg₂ (· - ·) (one_smul ℤ H).symm (one_smul ℤ E).symm
  have em : H-r • E = (1 : ℤ) • H - r • E := congrArg (· - r • E) (one_smul ℤ H).symm
  constructor
  · refine Eq.trans (congrArg₂ (fun x y => P ![x,x,y]) ea em) ((h.2 1 1 1 1 1 r).trans ?_)
    ring
  · refine Eq.trans (congrArg₂ (fun x y => P ![x,y,y]) ea em) ((h.2 1 1 1 r 1 r).trans ?_)
    ring

/-- Preserve the entire system at the initial order while removing its
common exceptional component. Its order is bounded by a nef square. -/
private theorem last_order [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (vx : IsProjectiveVariety k q) (dx : topologicalKrullDim X = 3)
    (H E : X.picardGroup) {v : ℤ} (cub : LineCubics q dx H E v)
    (nef : MMP.Mori.IsNef k q (picardRep (H-E))) (l : ℕ)
    (pos : 0 < sections q (H-(l : ℤ) • E)) :
    ∃ r : ℕ, l ≤ r ∧ sections q (H-(l : ℤ) • E) ≤ sections q (H-(r : ℤ) • E) ∧
      sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) := by
  classical
  let a : ℕ → ℤ := fun r => sections q (H-(r : ℤ) • E)
  let P : ℕ → Prop := fun r => a l ≤ a r
  have cap (r : ℕ) (hr : P r) : r ≤ v.toNat := by
    have eff : 0 < sections q (H-(r : ℤ) • E) := pos.trans_le hr
    have nn := nef_square_effective q vx dx _ _ eff nef
    have rot := rotate_product q dx (H-(r : ℤ) • E) (H-E) (H-E)
    have bound : 0 ≤ v-1-3*(r : ℤ) := nn.trans_eq (rot.trans (cub.residual r).1)
    omega
  let r := Nat.findGreatest P v.toNat
  have yes : P l := le_rfl
  have high : l ≤ r := Nat.le_findGreatest (cap l yes) yes
  have ok : a l ≤ a r := Nat.findGreatest_spec (cap l yes) yes
  have drop : a (r+1) < a r := by
    by_contra! ge
    have step : P (r+1) := ok.trans ge
    exact Nat.findGreatest_is_greatest (show Nat.findGreatest P v.toNat < r+1 from Nat.lt_succ_self r)
      (cap (r+1) step) step
  unfold a at drop
  rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,← sub_sub] at drop
  exact ⟨r,high,ok,drop⟩

def PrimeMember (X : Scheme.{u}) (b : X.picardGroup) : Prop :=
  ∃ (D : X.IdealSheafData) (cart : IsEffectiveCartierDivisor D),
    letI := cart
    IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 ∧ picardClass D = b

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 550000 in
private theorem prime_at_drop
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
theorem strict_bound (q : X ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    [IsProper q] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : LineCubics q dx H E (2*(n : ℤ)+8))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = q)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k m) ≅ sheafDual (canonicalBundle q))
    (nd : NoSurfaceDrop j) (r : ℕ) (hr : 2 ≤ r)
    (member : PrimeMember X (H-(r : ℤ) • E)) :
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    pointLineClass (sheafDual (canonicalBundle q)) = H-E →
      sections q (H-(r : ℤ) • E) ≤ (n : ℤ)+6-r*((r : ℤ)+1) := by
  intro cls
  obtain ⟨D,cart,int,dd,ord⟩ := member
  letI := cart
  letI := int
  letI := PanelG.threefoldAnticanonicalInvertible q dx
  let A := pointLineClass (sheafDual (canonicalBundle q))
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have up : P ![A,picardClass D,picardClass D] < P ![A,A,picardClass D] →
      2 * sections q (picardClass D) ≤ P ![A,picardClass D,picardClass D] + 4 :=
    Conic.strict_member_sections q dx D dd j tri pol (nd D.subscheme D.subschemeι dd)
  change A = H-E at cls
  rw [cls,ord] at up
  have first : P ![H-E,H-E,H-(r : ℤ) • E] = 2*(n : ℤ)+8-1-3*r := (cub.residual r).1
  have second : P ![H-E,H-(r : ℤ) • E,H-(r : ℤ) • E] =
      2*(n : ℤ)+8-2*r*((r : ℤ)+1) := (cub.residual r).2
  rw [first,second] at up
  have big : 2 ≤ (r : ℤ) := by omega
  have b := up (by nlinarith)
  linarith

def MemberBounds (q : X ⟶ Spec (.of k)) (H E : X.picardGroup) (n : ℕ) : Prop :=
  sections q (H-(2 : ℤ) • E) = (n : ℤ) ∧
  PrimeMember X (H-(2 : ℤ) • E) ∧
  sections q (H-(3 : ℤ) • E) ≤ max 0 ((n : ℤ)-6) ∧
  ∀ l : ℕ, 2 ≤ l → 0 < sections q (H-(l : ℤ) • E) →
    sections q (H-(l : ℤ) • E) ≤ (n : ℤ)+6-l*((l : ℤ)+1)

private theorem bounds [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (vx : IsProjectiveVariety k q) (dx : topologicalKrullDim X = 3)
    (H E : X.picardGroup) (cub : LineCubics q dx H E (2*(n : ℤ)+8))
    (nef : MMP.Mori.IsNef k q (picardRep (H-E)))
    (lower : (n : ℤ) ≤ sections q (H-(2 : ℤ) • E)) (large : 5 ≤ n)
    (prime : ∀ r : ℕ, sections q (H-(r : ℤ) • E-E) < sections q (H-(r : ℤ) • E) →
      PrimeMember X (H-(r : ℤ) • E))
    (upper : ∀ r : ℕ, 2 ≤ r → PrimeMember X (H-(r : ℤ) • E) →
      sections q (H-(r : ℤ) • E) ≤ (n : ℤ)+6-r*((r : ℤ)+1)) :
    MemberBounds q H E n := by
  have cap (l : ℕ) (hl : 2 ≤ l) (pos : 0 < sections q (H-(l : ℤ) • E)) :
      sections q (H-(l : ℤ) • E) ≤ (n : ℤ)+6-l*((l : ℤ)+1) := by
    obtain ⟨r,hr,keep,drop⟩ := last_order q vx dx H E cub nef l pos
    have ur := upper r (hl.trans hr) (prime r drop)
    have le : (l : ℤ) ≤ r := by omega
    have mono : (l : ℤ)*((l : ℤ)+1) ≤ (r : ℤ)*((r : ℤ)+1) :=
      mul_le_mul le (by omega) (by omega) (by omega)
    omega
  have second : sections q (H-(2 : ℤ) • E) = (n : ℤ) := by
    have bd := cap 2 (by decide) (by norm_num; omega)
    norm_num at bd
    omega
  have third : sections q (H-(3 : ℤ) • E) ≤ max 0 ((n : ℤ)-6) := by
    by_cases pos : 0 < sections q (H-(3 : ℤ) • E)
    · have bd := cap 3 (by decide) (by norm_num; exact pos)
      norm_num at bd
      omega
    · omega
  have gap : sections q (H-(2 : ℤ) • E-E) < sections q (H-(2 : ℤ) • E) := by
    have eq : H-(2 : ℤ) • E-E = H-(3 : ℤ) • E := by module
    rw [eq]
    omega
  exact ⟨second,prime 2 (by norm_num; exact gap),third,cap⟩

set_option maxHeartbeats 700000 in
theorem LineProjection.members
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n)
    (I : Y.IdealSheafData) (di : topologicalKrullDim I.subscheme ≤ 1)
    (h : LineProjection s dy I n) :
    let f := blowUpToBase I
    let q := f ≫ s
    letI := PanelG.threefoldAnticanonicalInvertible s dy
    let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
    let E := picardClass (exceptionalIdeal I)
    MemberBounds q H E n := by
  intro f q H E
  have original := h
  obtain ⟨nz,vx,sm,dx,cls,_,data,cub,sys⟩ := h
  let J := exceptionalIdeal I
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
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
    exact Conic.generated_nef q T (ProjectionSystem.transport q dx e sys).1
  obtain ⟨_,_,m,j,hj,_,_,tri,⟨pol⟩,_⟩ := sys
  letI := hj
  obtain ⟨rank,nd⟩ := LineProjection.no_surface_drop s dy v large I original j tri pol
  obtain ⟨surf,_⟩ := data
  letI : IsIntegral (exceptionalIdeal I).subscheme := surf.1.toIsVariety.toIsIntegral
  exact bounds q vx dx H E cub nef rank large (prime_at_drop s dy v I di dx surf.2.2)
    (fun r hr member => strict_bound q dx H E cub j tri pol nd r hr member cls)

end FanoThreefolds.PanelE.GenusBound.Line
