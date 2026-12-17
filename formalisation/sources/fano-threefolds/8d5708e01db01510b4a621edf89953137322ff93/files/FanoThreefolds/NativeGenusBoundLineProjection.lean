import FanoThreefolds.NativeGenusBoundLineGeneration
import FanoThreefolds.NativeGenusBoundLineExceptional
import FanoThreefolds.NativeGenusBoundLineExistence

/-! Projection of the original threefold from a polarized projective
line. The complete anticanonical system of the blowup is generated
and birational onto its image, with the full mixed cubic form. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf picardClass)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Line
open Point Flag LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance lineProjectionTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem line_pair {G : Type*} [AddCommGroup G] (B : G →+ G →+ ℤ)
    (sym : ∀ x y, B x y = B y x) (x z : G)
    (xx : B x x = 0) (xz : B x z = -1) (zz : B z z = 1)
    (a b c e : ℤ) :
    B (a • x-b • z) (c • x-e • z) = a*e+b*c+b*e := by
  have hx : B (a • x-b • z) x = b := by
    rw [sym,map_sub,map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul,xx,xz]
    ring
  have hz : B (a • x-b • z) z = -a-b := by
    rw [sym,map_sub,map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul,sym z x,xz,zz]
    ring
  rw [map_sub (B (a • x-b • z)),map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul,hx,hz]
  ring

private theorem triple {G : Type*} [AddCommGroup G]
    (P : MultilinearMap ℤ (fun _ : Fin 3 => G) ℤ) (H E : G) (v : ℤ)
    (rot : ∀ x y z : G, P ![x,y,z] = P ![y,z,x])
    (vol : v = P ![H,H,H])
    (cut : ∀ a b c e : ℤ, P ![E,a • H-b • E,c • H-e • E] = a*e+b*c+b*e)
    (a b c e m n : ℤ) :
    P ![a • H-b • E,c • H-e • E,m • H-n • E] =
      a*c*m*v - (a*e*n+b*c*n+b*e*m) - b*e*n := by
  have hh : P ![E,H,H] = 0 := by simpa using cut 1 0 1 0
  have he : P ![E,m • H-n • E,H] = n := by simpa using cut m n 1 0
  have ph : P ![m • H-n • E,H,H] = m*v := by
    rw [combination_first,hh,vol,mul_zero,sub_zero]
  have py : P ![H,c • H-e • E,m • H-n • E] = c*m*v - e*n := by
    rw [rot H,combination_first,he,rot H,ph]
    ring
  rw [combination_first,py,cut]
  ring

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {n : ℕ}

def LineCubics (q : X ⟶ Spec (.of k)) [IsProper q] (dx : topologicalKrullDim X = 3)
    (H E : X.picardGroup) (v : ℤ) : Prop :=
  let P := picardIntersection k q (𝟙 X) 3 dx.le
  (∀ a b c e : ℤ, P ![E,a • H-b • E,c • H-e • E] = a*e+b*c+b*e) ∧
  ∀ a b c e m n : ℤ, P ![a • H-b • E,c • H-e • E,m • H-n • E] =
    a*c*m*v - (a*e*n+b*c*n+b*e*m) - b*e*n

theorem line_products [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] (dy : topologicalKrullDim Y = 3)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    (dx : topologicalKrullDim (blowUp I) = 3) (a : Y.picardGroup)
    (data : LineMatrix ((exceptionalIdeal I).subschemeι ≫ blowUpToBase I ≫ s)
      (schemePullbackClassHom (exceptionalIdeal I).subschemeι
        (schemePullbackClassHom (blowUpToBase I) a))
      (schemePullbackClassHom (exceptionalIdeal I).subschemeι (picardClass (exceptionalIdeal I)))) :
    LineCubics (blowUpToBase I ≫ s) dx (schemePullbackClassHom (blowUpToBase I) a)
      (picardClass (exceptionalIdeal I)) (cube s dy a) := by
  let f := blowUpToBase I
  let q := f ≫ s
  let D := exceptionalIdeal I
  let E := picardClass D
  let H := schemePullbackClassHom f a
  let R := schemePullbackClassHom D.subschemeι
  letI : IsIntegral (blowUp I) := isIntegral_blowUp I nz
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase I ≫ s))
  have bir : IsBirational f := isBirational_blowUpToBase I nz
  letI : IsDominant f := bir.isDominant
  have vol : cube q dx H = cube s dy a := by
    have v := cube_pullback s f dx dy a
    rw [(degree_one_iff_isBirational f).mpr bir,Nat.cast_one,one_mul] at v
    exact v
  let P := picardIntersection k q (𝟙 _) 3 dx.le
  obtain ⟨surf,xx,xz,zz⟩ := data
  let B := DelPezzo.CubicPicard.form (D.subschemeι ≫ q) surf
  have cut (u v : (blowUp I).picardGroup) : P ![E,u,v] = B (R u) (R v) :=
    Section.cartier_pair q dx _ surf D.subschemeι rfl D D.ker_subschemeι u v
  have pair (a b c e : ℤ) : P ![E,a • H-b • E,c • H-e • E] = a*e+b*c+b*e := by
    rw [cut]
    simp only [map_sub R,map_zsmul R]
    exact line_pair B (DelPezzo.surfacePicardForm_comm _ surf.2.2.le) (R H) (R E)
      xx xz zz a b c e
  exact ⟨pair,triple P H E (cube s dy a) (rotate_product q dx)
    (vol.symm.trans (cube_diag q dx H)) pair⟩

theorem LineCubics.volume {q : X ⟶ Spec (.of k)} [IsProper q] {dx : topologicalKrullDim X = 3}
    {H E : X.picardGroup} {v : ℤ} (h : LineCubics q dx H E v) (m r : ℤ) :
    cube q dx (m • H-r • E) = m^3*v - 3*m*r^2 - r^3 := by
  rw [cube_diag,h.2 m r m r m r]
  ring

def LineProjection (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (I : Y.IdealSheafData) (n : ℕ) : Prop :=
  let f := blowUpToBase I
  let q := f ≫ s
  let D := exceptionalIdeal I
  letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  let E := picardClass D
  let L := sheafDual (canonicalBundle s)
  letI := PanelG.threefoldAnticanonicalInvertible s dy
  let H := schemePullbackClassHom f (pointLineClass L)
  let R := schemePullbackClassHom D.subschemeι
  I ≠ ⊥ ∧ ∃ (proj : IsProjectiveVariety k q) (sm : Smooth q)
      (dx : topologicalKrullDim (blowUp I) = 3),
    letI := proj
    letI := sm
    letI : IsProper q := isProper_of_isProjectiveMorphism q proj.isProjective
    let A := sheafDual (canonicalBundle q)
    letI := PanelG.threefoldAnticanonicalInvertible q dx
    pointLineClass A = H-E ∧
    Nonempty (A ⊗ divisorSheaf D ≅ (Scheme.Modules.pullback f).obj L) ∧
    LineMatrix (D.subschemeι ≫ q) (R H) (R E) ∧
    LineCubics q dx H E (2*(n : ℤ)+8) ∧
    ProjectionSystem q dx A (n+2)

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 500000 in
theorem projection_at_line (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8))
    (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y) [IsClosedImmersion i]
    (tri : i ≫ s = projToSpecCoeff k 1)
    (pol : (Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
      twistingSheaf (polyGrading k 1) 1)
    (h : LineBlowup s dy i.ker n) :
    LineProjection s dy i.ker n := by
  obtain ⟨nz,vx,sm,dx,cls,cmp,g⟩ := h
  let f := blowUpToBase i.ker
  let q := f ≫ s
  let D := exceptionalIdeal i.ker
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : IsProper s := isProper_of_isProjectiveMorphism s vy.isProjective
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsIntegral (blowUp i.ker) := isIntegral_blowUp i.ker nz
  letI : IsEffectiveCartierDivisor D := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal i.ker
  letI : IsProjectiveVariety k q := vx
  letI : Smooth q := sm
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let L := sheafDual (canonicalBundle s)
  let A := sheafDual (canonicalBundle q)
  letI : Stacks.Ample.IsInvertibleModule Y L := PanelG.threefoldAnticanonicalInvertible s dy
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) A :=
    PanelG.threefoldAnticanonicalInvertible q dx
  let E := picardClass D
  let H := schemePullbackClassHom f (pointLineClass L)
  have data := line_restriction s dy i tri pol dx
  have hv : selfIntersectionNumber k s (𝟙 Y) 3 dy.le L = 2*(n : ℤ)+8 := v.2.2.2
  have orig : cube s dy (pointLineClass L) = 2*(n : ℤ)+8 := (class_cube s dy L).trans hv
  have c := line_products s dy i.ker nz dx (pointLineClass L) data
  rw [orig] at c
  have cm : LineCubics q dx H E (2*(n : ℤ)+8) := c
  have vol : selfIntersectionNumber k q (𝟙 _) 3 dx.le A = 2 * ((n+2 : ℕ) : ℤ) := by
    have eq : pointLineClass A = (1 : ℤ) • H - (1 : ℤ) • E :=
      Eq.trans cls (congrArg₂ (· - ·) (one_smul ℤ H).symm (one_smul ℤ E).symm)
    refine (class_cube q dx A).symm.trans ((congrArg (cube q dx) eq).trans
      ((cm.volume 1 1).trans ?_))
    push_cast
    ring
  exact ⟨nz,vx,sm,dx,cls,cmp,data,cm,Generated.birational_of_cube q dx A g vol⟩

/-- Original-field projection with no supplied choice of centre. -/
theorem exists_line_projection (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy (2*(n : ℤ)+8)) (large : 5 ≤ n) :
    ∃ (i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y), IsClosedImmersion i ∧
      i ≫ s = projToSpecCoeff k 1 ∧
      Nonempty ((Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
        twistingSheaf (polyGrading k 1) 1) ∧ LineProjection s dy i.ker n := by
  obtain ⟨i,hi,tri,⟨pol⟩,h⟩ := project_from_line s dy v large (Conic.hasLine_of_volume s dy v large)
  letI := hi
  exact ⟨i,hi,tri,⟨pol⟩,projection_at_line s dy v i tri pol h⟩

end FanoThreefolds.PanelE.GenusBound.Line
