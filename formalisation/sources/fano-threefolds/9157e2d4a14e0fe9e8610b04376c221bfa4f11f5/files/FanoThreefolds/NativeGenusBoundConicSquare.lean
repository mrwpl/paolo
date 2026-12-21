import FanoThreefolds.NativeGenusBoundConicMembers
import FanoThreefolds.NativeGenusBoundConicImmersion
import FanoThreefolds.NativeGenusBoundLineSquare

/-! The mixed curve on a double-conic member has canonical degree
2n−4. Exact subtraction of its surface uses H¹ of the negative
exceptional divisor on the original free-conic blowup. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.DegreeBound.HighDegree (markingConic_integral markingConic_smooth)
open MMP.Threefold.Bridges (twistOne)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Point Flag LowGenus GenericNormal Products

attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y C : Scheme.{u}} {n m : ℕ}

private theorem curve_vanishing (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) {v : ℤ} (h : AtVolume s dy v)
    (i : C ⟶ Y) [IsClosedImmersion i] [IsIntegral C] [Smooth (i ≫ s)]
    (dc : topologicalKrullDim C = 1) (nz : i.ker ≠ ⊥) :
    Subsingleton (cohomologyOverField k (blowUpToBase i.ker ≫ s)
      (SheafOfModules.unit (blowUp i.ker).ringCatSheaf) 1) := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian Y := {}
  letI : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field s)
  letI : MMP.Mori.IsVariety k s := vy.toIsVariety
  letI : IsVariety k (i ≫ s) := { toIsIntegral := inferInstance }
  letI : MMP.Mori.IsVariety k (i ≫ s) := inferInstanceAs (IsVariety k (i ≫ s))
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dy
  letI : SmoothOfRelativeDimension 1 (i ≫ s) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety (i ≫ s) 1 dc
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (Stacks.Conormal.conormalSheaf i) 2 :=
    Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension i s 3 1
  exact Line.blowup_unit_vanishing s i nz 1
    (PanelG.API20261207.fanoStructureSheafVanishingStatement_proved k Y s dy h.1 1 (by decide))

private theorem negative_none [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q]
    (vx : IsProjectiveVariety k q) (dx : topologicalKrullDim X = 3)
    (H E : X.picardGroup) {v : ℤ} (cub : Cubics q dx H E v)
    (nef : MMP.Mori.IsNef k q (picardRep (H-E))) : sections q (-E) = 0 := by
  have hn : 0 ≤ sections q (-E) := Int.natCast_nonneg _
  refine le_antisymm (le_of_not_gt fun pos => ?_) hn
  have nn := nef_square_effective q vx dx (-E) (H-E) pos nef
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  have eh : H-E = (1 : ℤ) • H - (1 : ℤ) • E :=
    congrArg₂ (· - ·) (one_smul ℤ H).symm (one_smul ℤ E).symm
  have ee : -E = (0 : ℤ) • H - (1 : ℤ) • E := by rw [zero_smul,one_smul,zero_sub]
  have mixed : P ![-E,H-E,H-E] = -4 :=
    (congrArg₂ (fun x y => P ![x,y,y]) ee eh).trans ((cub.2 0 1 1 1 1 1).trans (by ring))
  exact (by decide : ¬ (0 : ℤ) ≤ -4) (nn.trans_eq mixed)

set_option maxHeartbeats 500000 in
theorem ConicProjection.negative_vanishing
    (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8))
    (i : (standard k).subscheme ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = (standard k).subschemeι ≫ projToSpecCoeff k 2)
    (h : ConicProjection s dy i.ker n) :
    let q := blowUpToBase i.ker ≫ s
    let E := picardClass (exceptionalIdeal i.ker)
    Subsingleton (cohomologyOverField k q (picardRep (-E)) 1) := by
  intro q E
  obtain ⟨nz,vx,sm,dx,cls,_,data,cub,_,_,sys⟩ := h
  let J := exceptionalIdeal i.ker
  letI : IsIntegral (standard k).subscheme := markingConic_integral k
  letI : Smooth (i ≫ s) := by rw [tri]; exact markingConic_smooth k
  have van := curve_vanishing s dy v i (standard_dim k) nz
  letI : IsIntegral (blowUp i.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  letI : IsEffectiveCartierDivisor J := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  let L := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A := PanelG.threefoldAnticanonicalInvertible q dx
  let H := schemePullbackClassHom (blowUpToBase i.ker) (pointLineClass L)
  have nef : MMP.Mori.IsNef k q (picardRep (H-E)) := by
    let T := picardRep (H-E)
    letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) T := isInvertible_picardRep _
    have eq : pointLineClass A = pointLineClass T := cls.trans (picardClass_picardRep _).symm
    obtain ⟨e⟩ := ((blowUp i.ker).picardClass_eq_iff A T _ _).mp eq
    exact generated_nef q T (ProjectionSystem.transport q dx e sys).1
  obtain ⟨surf,_⟩ := data
  letI : IsIntegral J.subscheme := surf.1.toIsVariety.toIsIntegral
  exact Line.negative_cartier_h1 q J (negative_none q vx dx H E cub nef) van

private theorem square_cut (q : X ⟶ Spec (.of k)) [IsProper q]
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (C : D.subscheme.IdealSheafData) [IsEffectiveCartierDivisor C]
    (A E : X.picardGroup)
    (cls : picardClass C = schemePullbackClassHom D.subschemeι A)
    (rel : picardClass D = A-E)
    (van : Subsingleton (cohomologyOverField k q (picardRep (-E)) 1))
    (bd : sections (C.subschemeι ≫ D.subschemeι ≫ q)
      ((2 : ℤ) • schemePullbackClassHom C.subschemeι
        (schemePullbackClassHom D.subschemeι (picardClass D))) = 3*(n : ℤ)-6) :
    sections q ((2 : ℤ) • picardClass D) ≤ sections q (picardClass D) +
      sections q (A-(2 : ℤ) • E) + (3*(n : ℤ)-6) := by
  let R := schemePullbackClassHom D.subschemeι
  let S := schemePullbackClassHom C.subschemeι
  let B := picardClass D
  let T := (2 : ℤ) • B - A
  have first : (2 : ℤ) • B - B = B := by module
  have second : T-B = -E := by unfold T B; rw [rel]; module
  have third : T = A-(2 : ℤ) • E := by unfold T B; rw [rel]; module
  have h : Subsingleton (cohomologyOverField k q (picardRep (T-B)) 1) := by rw [second]; exact van
  have exactCut := exact_subtract_cartier q D T h
  have main := subtract_cartier q D ((2 : ℤ) • B)
  have inner := subtract_cartier (D.subschemeι ≫ q) C (R ((2 : ℤ) • B))
  have comp : R ((2 : ℤ) • B) - picardClass C = R T := by rw [cls]; exact (map_sub R _ _).symm
  have twice : S (R ((2 : ℤ) • B)) = (2 : ℤ) • S (R B) := by rw [map_zsmul R,map_zsmul S]
  change sections q T = sections q (T-B) + sections (D.subschemeι ≫ q) (R T) at exactCut
  change sections q ((2 : ℤ) • B) ≤ sections q ((2 : ℤ) • B - B) +
    sections (D.subschemeι ≫ q) (R ((2 : ℤ) • B)) at main
  change sections (D.subschemeι ≫ q) (R ((2 : ℤ) • B)) ≤
    sections (D.subschemeι ≫ q) (R ((2 : ℤ) • B)-picardClass C) +
      sections (C.subschemeι ≫ D.subschemeι ≫ q) (S (R ((2 : ℤ) • B))) at inner
  rw [first] at main
  rw [comp,twice] at inner
  change sections (C.subschemeι ≫ D.subschemeι ≫ q) ((2 : ℤ) • S (R B)) = _ at bd
  have nonneg : 0 ≤ sections q (T-B) := Int.natCast_nonneg _
  rw [← third]
  change sections q ((2 : ℤ) • B) ≤ sections q B + sections q T + _
  omega



set_option maxHeartbeats 650000 in
theorem quadratic_bound (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s] [Smooth s]
    [IsProper s] (dx : topologicalKrullDim X = 3) (H E : X.picardGroup)
    (cub : Cubics s dx H E (2*((n+2 : ℕ) : ℤ)+8))
    (anti : letI := PanelG.threefoldAnticanonicalInvertible s dx
            pointLineClass (sheafDual (canonicalBundle s)) = H-E) (large : 6 ≤ n)
    (rank : sections s (H-(2 : ℤ) • E) = (n : ℤ))
    (member : Line.PrimeMember X (H-(2 : ℤ) • E))
    (van : Subsingleton (cohomologyOverField k s (picardRep (-E)) 1))
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = s)
    (pol : (Scheme.Modules.pullback j).obj (twistOne k m) ≅ sheafDual (canonicalBundle s))
    (nd : NoSurfaceDrop j) :
    sections s ((2 : ℤ) • (H-(2 : ℤ) • E)) ≤ 4*(n : ℤ)-6 + sections s (H-(3 : ℤ) • E) := by
  obtain ⟨D,cart,int,dd,ord⟩ := member
  letI := cart
  letI := int
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  let q := D.subschemeι ≫ s
  let g := D.subschemeι ≫ j
  let R := schemePullbackClassHom D.subschemeι
  letI : IsProper q := properCutProjection s D
  letI : IsProper g := properCutProjection j D
  letI := PanelG.threefoldAnticanonicalInvertible s dx
  have face : g ≫ projToSpecCoeff k m = q :=
    (Category.assoc D.subschemeι j _).trans (congrArg (D.subschemeι ≫ ·) tri)
  obtain ⟨C,eff,ic,dc,cl⟩ := integral_surface_cut q dd g face (nd D.subscheme D.subschemeι dd)
  letI := eff
  letI := ic
  let A := pointLineClass (sheafDual (canonicalBundle s))
  have polClass : schemePullbackClassHom j (pointLineClass (twistOne k m)) = A :=
    DelPezzo.CubicPicard.pullbackClass_of_iso j (twistOne k m)
      (sheafDual (canonicalBundle s)) _ _ pol
  have cc : picardClass C = R A := cl.trans ((pull_comp D.subschemeι j _).symm.trans (congrArg R polClass))
  change A = H-E at anti
  have mixed : picardIntersection k s (𝟙 X) 3 dx.le ![A,picardClass D,picardClass D] =
      2*(n : ℤ)-4 := by
    rw [anti,ord]
    exact (cub.residual 2).2.1.trans (by push_cast; ring)
  have calcC := Line.section_curve_square (n:=n) s dx D dd C dc (by omega) cc mixed
  have rel : picardClass D = A-E := by rw [anti,ord]; module
  have bound := square_cut (n:=n) s D C A E cc rel van calcC.2.2
  have et : A-(2 : ℤ) • E = H-(3 : ℤ) • E := by rw [anti]; module
  rw [ord,rank,et] at bound
  omega

end FanoThreefolds.PanelE.GenusBound.Conic
