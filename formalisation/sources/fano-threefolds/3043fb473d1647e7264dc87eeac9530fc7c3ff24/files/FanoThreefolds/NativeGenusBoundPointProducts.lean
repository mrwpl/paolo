import FanoThreefolds.NativeGenusBoundPointCube
import MMP.AlgebraicGeometry.Positivity.NakaiMoishezonKleiman

/-! Intersection calculations for integral multiplicities at the point. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

theorem combination_first {G : Type*} [AddCommGroup G]
    (P : MultilinearMap ℤ (fun _ : Fin 3 => G) ℤ) (b e x y : G) (m n : ℤ) :
    P ![m • b - n • e,x,y] = m * P ![b,x,y] - n * P ![e,x,y] := by
  let δ : G →ₗ[ℤ] ℤ := P.toLinearMap ![b,x,y] 0
  have ev (a : G) : P ![a,x,y] = δ a := by
    change _ = P (Function.update ![b,x,y] 0 a)
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  rw [ev,ev b,ev e,map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  simp only [Int.cast_id]

theorem rotate_product (s : X ⟶ Spec (.of k)) [IsProper s] (d : topologicalKrullDim X = 3)
    (x y z : X.picardGroup) :
    let P := picardIntersection k s (𝟙 X) 3 d.le
    P ![x,y,z] = P ![y,z,x] := by
  let q : Fin 3 → X.picardGroup := ![x,y,z]
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  have eq : (fun i => q (σ i)) = ![y,z,x] := by
    funext i
    fin_cases i <;> simp [q,σ,Equiv.swap_apply_def]
  have perm := intersectionNumber_comp_perm k s (𝟙 X) 3 d.le (fun i => picardRep (q i)) σ
  change picardIntersection k s (𝟙 X) 3 d.le (fun i => q (σ i)) =
    picardIntersection k s (𝟙 X) 3 d.le q at perm
  rw [eq] at perm
  exact perm.symm

theorem cube_diag (s : X ⟶ Spec (.of k)) [IsProper s] (d : topologicalKrullDim X = 3)
    (x : X.picardGroup) :
    cube s d x = picardIntersection k s (𝟙 X) 3 d.le ![x,x,x] := by
  have eq : (![x,x,x] : Fin 3 → X.picardGroup) = fun _ => x := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  rfl

private theorem expand_product {G : Type*} [AddCommGroup G]
    (P : MultilinearMap ℤ (fun _ : Fin 3 => G) ℤ) (B E : G) (z : ℤ)
    (rot : ∀ x y w : G, P ![x,y,w] = P ![y,w,x])
    (diag : z = P ![B,B,B])
    (pair : ∀ a b c e : ℤ, P ![E,a • B-b • E,c • B-e • E] = b*e)
    (a b c e m n : ℤ) :
    P ![a • B-b • E,c • B-e • E,m • B-n • E] = a*c*m*z - b*e*n := by
  have eb : P ![E,B,B] = 0 := by simpa only [one_smul,zero_smul,sub_zero,mul_zero] using pair 1 0 1 0
  have ex : P ![E,m • B-n • E,B] = 0 := by
    simpa only [one_smul,zero_smul,sub_zero,mul_zero] using pair m n 1 0
  have bb : P ![m • B-n • E,B,B] = m * z := by
    rw [combination_first,eb,diag,mul_zero,sub_zero]
  have bx : P ![B,c • B-e • E,m • B-n • E] = c*m*z := by
    rw [rot B,combination_first,ex,rot B,bb]
    ring
  rw [combination_first,bx,pair]
  ring

set_option maxHeartbeats 600000 in
/-- All mixed triple products of point transforms are computed by the
pullback cube and the exceptional plane, on the actual point blowup. -/
theorem point_products [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] [Smooth s] [SmoothOfRelativeDimension 3 s]
    (dim : topologicalKrullDim Y = 3) (p : Spec (.of k) ⟶ Y) [IsClosedImmersion p]
    (hp : p ≫ s = 𝟙 _) (nz : p.ker ≠ ⊥) (d : topologicalKrullDim (blowUp p.ker) = 3)
    (h : Y.picardGroup) :
    let f := blowUpToBase p.ker
    let B := schemePullbackClassHom f h
    let E := picardClass (exceptionalIdeal p.ker)
    ∀ a b c e m n : ℤ,
    picardIntersection k (f ≫ s) (𝟙 _) 3 d.le ![a • B-b • E,c • B-e • E,m • B-n • E] =
      a*c*m*cube s dim h - b*e*n := by
  let f := blowUpToBase p.ker
  let D := exceptionalIdeal p.ker
  let q := f ≫ s
  let B := schemePullbackClassHom f h
  let E := picardClass D
  letI : IsIntegral (blowUp p.ker) := isIntegral_blowUp p.ker nz
  letI : IsProper q := inferInstanceAs (IsProper (blowUpToBase p.ker ≫ s))
  have bir : IsBirational f := isBirational_blowUpToBase p.ker nz
  letI : IsDominant f := bir.isDominant
  have vol : cube q d B = cube s dim h := by
    have v := cube_pullback s f d dim h
    rw [(degree_one_iff_isBirational f).mpr bir,Nat.cast_one,one_mul] at v
    exact v
  obtain ⟨u,w,⟨twist⟩⟩ := exceptional_plane s p hp
  let j := u.hom ≫ D.subschemeι
  let r := schemePullbackClassHom j
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (u.hom ≫ D.subschemeι))
  have tri : j ≫ f = projToSpecCoeff k 2 ≫ p := (Category.assoc _ _ _).trans w
  have face : j ≫ q = projToSpecCoeff k 2 := by
    unfold q
    rw [← Category.assoc,tri,Category.assoc,hp,Category.comp_id]
  have ker : j.ker = D := (Scheme.Hom.ker_comp_of_isIso u.hom D.subschemeι).trans D.ker_subschemeι
  obtain ⟨triv,neg⟩ := plane_classes p j tri twist h
  let L := planeTwistClass k 1
  have rb : r B = 0 := triv
  have re : r E = -L := neg
  have res (a b : ℤ) : r (a • B-b • E) = b • L := by
    rw [map_sub,map_zsmul,map_zsmul,rb,re,smul_zero,smul_neg,zero_sub,neg_neg]
  let P := picardIntersection k q (𝟙 _) 3 d.le
  let Q := DelPezzo.CubicPicard.form (projToSpecCoeff k 2) (plane_surface k)
  have cut (x y : (blowUp p.ker).picardGroup) : P ![E,x,y] = Q (r x) (r y) :=
    Section.cartier_pair q d _ (plane_surface k) j face D ker x y
  have sq : Q L L = 1 := plane_square k
  have pair (a b c e : ℤ) : P ![E,a • B-b • E,c • B-e • E] = b*e := by
    rw [cut,res,res,map_zsmul Q,AddMonoidHom.zsmul_apply,map_zsmul (Q L),sq,zsmul_eq_mul,
      zsmul_eq_mul,mul_one]
    simp only [Int.cast_id]
  change ∀ a b c e m n : ℤ, P ![a • B-b • E,c • B-e • E,m • B-n • E] =
    a*c*m*cube s dim h - b*e*n
  intro a b c e m n
  rw [← vol]
  exact expand_product P B E (cube q d B) (rotate_product q d) (cube_diag q d B) pair a b c e m n

theorem nef_cube (s : X ⟶ Spec (.of k)) [vx : IsProjectiveVariety k s]
    (d : topologicalKrullDim X = 3) (L : X.Modules) [hL : Stacks.Ample.IsInvertibleModule X L]
    (nef : MMP.Mori.IsNef k s L) : 0 ≤ cube s d (X.picardClass L hL) := by
  letI : IsProper s := isProper_of_isProjectiveMorphism s vx.isProjective
  letI : IsIntegral X := vx.toIsVariety.toIsIntegral
  have h := MMP.Mori.sheafSelfIntersectionNumber_nonneg_of_isNef k s vx L nef X (𝟙 X) (d := 3) d
  refine le_trans ?_ (class_cube s d L).ge
  simpa only [selfIntersectionNumber,MMP.Mori.sheafSelfIntersectionNumber,
    MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber] using h

end FanoThreefolds.PanelE.GenusBound.Point
