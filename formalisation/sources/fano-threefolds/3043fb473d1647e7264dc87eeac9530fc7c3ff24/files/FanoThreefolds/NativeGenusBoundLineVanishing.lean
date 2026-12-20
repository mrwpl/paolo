import FanoThreefolds.NativeGenusBoundCentreVanishing
import FanoThreefolds.NativeGenusBoundLineMembers
import FanoThreefolds.APIFanoVanishingProof

/-! The smooth line blowup has vanishing higher structure cohomology.
The restriction of constants to the integral exceptional divisor is an
isomorphism, so its negative has vanishing first cohomology. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line
open Flag Point LowGenus

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}

set_option maxHeartbeats 450000 in
private theorem first_of_exact (q : X ⟶ Spec (.of k)) [IsProper q] (j : Y ⟶ X)
    [IsClosedImmersion j] (M N : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    {a : M ⟶ N} {b : N ⟶ (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback j).obj N)}
    {w : a ≫ b = 0} (seq : (ShortComplex.mk a b w).ShortExact)
    (van : Subsingleton (cohomologyOverField k q N 1))
    (ranks : Module.finrank k (cohomologyOverField k q N 0) =
      Module.finrank k (cohomologyOverField k q M 0) +
      Module.finrank k (cohomologyOverField k (j ≫ q) ((Scheme.Modules.pullback j).obj N) 0)) :
    Subsingleton (cohomologyOverField k q M 1) := by
  let C := (Scheme.Modules.pullback j).obj N
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q N
  letI : C.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k (j ≫ q) C
  letI := finiteDimensional_cohomologyOverField_of_isProper k q M 0
  letI := finiteDimensional_cohomologyOverField_of_isProper k q N 0
  letI : ((Scheme.Modules.pushforward j).obj C).IsCoherent :=
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_X₃_of_shortExact_modules seq
      inferInstance inferInstance
  letI := finiteDimensional_cohomologyOverField_of_isProper k q ((Scheme.Modules.pushforward j).obj C) 0
  obtain ⟨δ,inj,exc,tail,last⟩ := exists_cohomologyOverField_longExactSequence k q seq
  let a₀ := (cohomologyOverFieldMap k q a 0).hom
  let b₀ := (cohomologyOverFieldMap k q b 0).hom
  have ker : LinearMap.ker b₀ = LinearMap.range a₀ := LinearMap.exact_iff.mp (exc 0)
  have rank := b₀.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj inj] at rank
  change Module.finrank k (cohomologyOverField k q N 0) =
    Module.finrank k (cohomologyOverField k q M 0) + Module.finrank k (cohomologyOverField k (j ≫ q) C 0)
    at ranks
  rw [finrank_cohomologyOverField_pushforward_of_isClosedImmersion k j q C 0] at ranks
  have surj : Function.Surjective b₀ := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact Nat.add_right_cancel (rank.trans (ranks.trans (Nat.add_comm _ _)))
  have zero (x : cohomologyOverField k q M 1) : x = 0 := by
    obtain ⟨y,hy⟩ := (last 0 x).mp (van.elim _ _)
    exact hy.symm.trans ((tail 0 y).mpr (surj y))
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

variable [IsAlgClosed k]

set_option maxHeartbeats 500000 in
theorem negative_cartier_h1 [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D] [IsIntegral D.subscheme]
    (dead : sections q (-picardClass D) = 0)
    (van : Subsingleton (cohomologyOverField k q (SheafOfModules.unit X.ringCatSheaf) 1)) :
    Subsingleton (cohomologyOverField k q (picardRep (-picardClass D)) 1) := by
  let M := picardRep (-picardClass D)
  let L := Stacks.Divisors.modulesInvertibleSheaf D
  let N := Stacks.SheafOfModules.schemeTensor X M L
  letI hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M :=
    isInvertible_picardRep (-picardClass D)
  let hL := Stacks.Divisors.isInvertible_invertibleSheaf_picard D
  let hN := Stacks.SheafOfModules.isInvertible_schemeTensor X M L hM hL
  letI inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N := hN.toAlgebraicGeometry
  have cls : X.picardClass N inv = 0 := by
    refine (Stacks.SheafOfModules.picardClass_schemeTensor X M L hM hL).trans ?_
    change X.picardClass M hM + picardClass D = 0
    exact (congrArg (· + picardClass D) (picardClass_picardRep (-picardClass D))).trans
      (neg_add_cancel _)
  obtain ⟨e⟩ := (X.picardClass_eq_zero_iff N inv).mp cls
  have sub : Subsingleton (cohomologyOverField k q N 1) :=
    (cohomologyOverFieldIso k q e 1).toLinearEquiv.toEquiv.subsingleton_congr.mpr van
  obtain ⟨_,seq⟩ := Stacks.Divisors.isShortExactTwistSequence_canonicalSections D M
  apply first_of_exact q D.subschemeι M N seq sub
  have left := sections_class q N inv
  have right := sections_pullback q D.subschemeι N
  rw [cls,Conic.constant_sections] at left
  rw [cls,map_zero,Conic.constant_sections] at right
  change (Module.finrank k (cohomologyOverField k q M 0) : ℤ) = 0 at dead
  omega

private theorem negative_none [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (vx : IsProjectiveVariety k q) (dx : topologicalKrullDim X = 3)
    (H E : X.picardGroup) {v : ℤ} (cub : LineCubics q dx H E v)
    (nef : MMP.Mori.IsNef k q (picardRep (H-E))) : sections q (-E) = 0 := by
  have hn : 0 ≤ sections q (-E) := Int.natCast_nonneg _
  refine le_antisymm (le_of_not_gt fun pos => ?_) hn
  have nn := nef_square_effective q vx dx (-E) (H-E) pos nef
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have eh : H-E = (1 : ℤ) • H - (1 : ℤ) • E :=
    congrArg₂ (· - ·) (one_smul ℤ H).symm (one_smul ℤ E).symm
  have ee : -E = (0 : ℤ) • H - (1 : ℤ) • E := by rw [zero_smul,one_smul,zero_sub]
  have mixed : P ![-E,H-E,H-E] = -3 :=
    (congrArg₂ (fun x y => P ![x,y,y]) ee eh).trans ((cub.2 0 1 1 1 1 1).trans (by ring))
  exact (by decide : ¬ (0 : ℤ) ≤ -3) (nn.trans_eq mixed)

variable [CharZero k]

set_option maxHeartbeats 650000 in
theorem LineProjection.vanishing
    (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8))
    (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = projToSpecCoeff k 1)
    (pol : (Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
      twistingSheaf (polyGrading k 1) 1)
    (h : LineProjection s dy i.ker n) :
    let f := blowUpToBase i.ker
    let q := f ≫ s
    let E := picardClass (exceptionalIdeal i.ker)
    (∀ d : ℕ, 0 < d → Subsingleton (cohomologyOverField k q
      (SheafOfModules.unit (blowUp i.ker).ringCatSheaf) d)) ∧
    Subsingleton (cohomologyOverField k q (picardRep (-E)) 1) := by
  intro f q E
  obtain ⟨nz,vx,sm,dx,cls,_,data,cub,sys⟩ := h
  let J := exceptionalIdeal i.ker
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : IsIntegral (blowUp i.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  let L := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A := PanelG.threefoldAnticanonicalInvertible q dx
  let H := schemePullbackClassHom f (pointLineClass L)
  obtain ⟨_,_,_,rank,_,_⟩ := line_centre s dy i tri pol
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (Stacks.Conormal.conormalSheaf i.ker.subschemeι) 2 :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u}
      (Stacks.Conormal.conormalDegreeOneIso i.ker.subschemeι).symm rank
  have van (d : ℕ) (hd : 0 < d) :
      Subsingleton (cohomologyOverField k q (SheafOfModules.unit (blowUp i.ker).ringCatSheaf) d) := by
    have hy := PanelG.API20261207.fanoStructureSheafVanishingStatement_proved k Y s dy v.1 d hd
    have up := blowup_unit_vanishing s i.ker.subschemeι (by rw [i.ker.ker_subschemeι]; exact nz) d hy
    rw [i.ker.ker_subschemeι] at up
    exact up
  have nef : MMP.Mori.IsNef k q (picardRep (H-E)) := by
    let T := picardRep (H-E)
    letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) T := isInvertible_picardRep _
    have eq : pointLineClass A = pointLineClass T := cls.trans (picardClass_picardRep _).symm
    obtain ⟨e⟩ := ((blowUp i.ker).picardClass_eq_iff A T _ _).mp eq
    exact Conic.generated_nef q T (ProjectionSystem.transport q dx e sys).1
  obtain ⟨surf,_⟩ := data
  letI : IsIntegral J.subscheme := surf.1.toIsVariety.toIsIntegral
  exact ⟨van,negative_cartier_h1 q J (negative_none q vx dx H E cub nef) (van 1 (by decide))⟩

end FanoThreefolds.PanelE.GenusBound.Line
