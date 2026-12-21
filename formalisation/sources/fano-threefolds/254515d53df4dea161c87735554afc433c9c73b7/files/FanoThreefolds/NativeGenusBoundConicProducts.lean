import FanoThreefolds.NativeGenusBoundConicRestriction
import FanoThreefolds.NativeGenusBoundPointProducts

/-! The complete cubic form on pullback and exceptional generators of
the conic blowup, including signed residual multiplicities. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (picardClass)
open Stacks.Picard (schemePullbackClassHom)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Flag Point

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem ruling_pair {G : Type*} [AddCommGroup G] (B : G →+ G →+ ℤ)
    (sym : ∀ x y, B x y = B y x) (x z : G)
    (xx : B x x = 0) (xz : B x z = -2) (zz : B z z = 0)
    (a b c e : ℤ) :
    B (a • x-b • z) (c • x-e • z) = 2 * (a*e+b*c) := by
  have hx : B (a • x-b • z) x = 2*b := by
    rw [sym,map_sub,map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul,xx,xz]
    ring
  have hz : B (a • x-b • z) z = -2*a := by
    rw [sym,map_sub,map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul,sym z x,xz,zz]
    ring
  rw [map_sub (B (a • x-b • z)),map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul,hx,hz]
  ring

private theorem cubic_expansion {G : Type*} [AddCommGroup G]
    (P : MultilinearMap ℤ (fun _ : Fin 3 => G) ℤ) (H E : G) (v : ℤ)
    (rot : ∀ x y z : G, P ![x,y,z] = P ![y,z,x])
    (vol : v = P ![H,H,H])
    (cut : ∀ a b c e : ℤ, P ![E,a • H-b • E,c • H-e • E] = 2*(a*e+b*c))
    (a b c e m n : ℤ) :
    P ![a • H-b • E,c • H-e • E,m • H-n • E] =
      a*c*m*v - 2*(a*e*n+b*c*n+b*e*m) := by
  have hh : P ![E,H,H] = 0 := by simpa using cut 1 0 1 0
  have he : P ![E,m • H-n • E,H] = 2*n := by simpa using cut m n 1 0
  have ph : P ![m • H-n • E,H,H] = m*v := by
    rw [combination_first,hh,vol,mul_zero,sub_zero]
  have py : P ![H,c • H-e • E,m • H-n • E] = c*m*v - 2*e*n := by
    rw [rot H,combination_first,he,rot H,ph]
    ring
  rw [combination_first,py,cut]
  ring

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- Numerical identities on the actual proper threefold, phrased with
the intersection map of its full integral Picard group. -/
def Cubics (q : X ⟶ Spec (.of k)) [IsProper q] (d : topologicalKrullDim X = 3)
    (H E : X.picardGroup) (v : ℤ) : Prop :=
  let P := picardIntersection k q (𝟙 X) 3 d.le
  (∀ a b c e : ℤ, P ![E,a • H-b • E,c • H-e • E] = 2*(a*e+b*c)) ∧
  ∀ a b c e m n : ℤ, P ![a • H-b • E,c • H-e • E,m • H-n • E] =
    a*c*m*v - 2*(a*e*n+b*c*n+b*e*m)

theorem conic_products [IsIntegral Y] [IsLocallyNoetherian Y]
    (s : Y ⟶ Spec (.of k)) [IsProper s] (dy : topologicalKrullDim Y = 3)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    (dx : topologicalKrullDim (blowUp I) = 3) (a : Y.picardGroup)
    (data : RestrictionNumbers ((exceptionalIdeal I).subschemeι ≫ blowUpToBase I ≫ s)
      (schemePullbackClassHom (exceptionalIdeal I).subschemeι
        (schemePullbackClassHom (blowUpToBase I) a))
      (schemePullbackClassHom (exceptionalIdeal I).subschemeι (picardClass (exceptionalIdeal I)))) :
    Cubics (blowUpToBase I ≫ s) dx (schemePullbackClassHom (blowUpToBase I) a)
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
  obtain ⟨surf,xx,xz,zz,_,_⟩ := data
  let B := DelPezzo.CubicPicard.form (D.subschemeι ≫ q) surf
  have cut (u v : (blowUp I).picardGroup) : P ![E,u,v] = B (R u) (R v) :=
    Section.cartier_pair q dx _ surf D.subschemeι rfl D D.ker_subschemeι u v
  have pair (a b c e : ℤ) : P ![E,a • H-b • E,c • H-e • E] = 2*(a*e+b*c) := by
    rw [cut]
    simp only [map_sub R,map_zsmul R]
    exact ruling_pair B (DelPezzo.surfacePicardForm_comm _ surf.2.2.le) (R H) (R E)
      xx xz zz a b c e
  exact ⟨pair,cubic_expansion P H E (cube s dy a) (rotate_product q dx)
    (vol.symm.trans (cube_diag q dx H)) pair⟩

variable {q : X ⟶ Spec (.of k)} [IsProper q] {d : topologicalKrullDim X = 3}
  {H E : X.picardGroup} {v : ℤ}

theorem Cubics.volume (h : Cubics q d H E v) (m n : ℤ) :
    cube q d (m • H-n • E) = m^3*v - 6*m*n^2 := by
  rw [cube_diag,h.2 m n m n m n]
  ring

theorem Cubics.residual (h : Cubics q d H E v) (r : ℤ) :
    let P := picardIntersection k q (𝟙 X) 3 d.le
    let A := H-E
    let D := H-r • E
    P ![A,A,D] = v-2-4*r ∧ P ![A,D,D] = v-4*r-2*r^2 ∧ P ![E,A,D] = 2*(r+1) := by
  have first := h.2 1 1 1 1 1 r
  have second := h.2 1 1 1 r 1 r
  have third := h.1 1 1 1 r
  let P := picardIntersection k q (𝟙 X) 3 d.le
  have ea : H-E = (1 : ℤ) • H - (1 : ℤ) • E :=
    congrArg₂ (· - ·) (one_smul ℤ H).symm (one_smul ℤ E).symm
  have ed : H-r • E = (1 : ℤ) • H - r • E := congrArg (· - r • E) (one_smul ℤ H).symm
  constructor
  · refine Eq.trans (congrArg₂ (fun x y => P ![x,x,y]) ea ed) (first.trans ?_)
    ring
  constructor
  · refine Eq.trans (congrArg₂ (fun x y => P ![x,y,y]) ea ed) (second.trans ?_)
    ring
  · refine Eq.trans (congrArg₂ (fun x y => P ![E,x,y]) ea ed) (third.trans ?_)
    ring

theorem Cubics.strict_restriction (h : Cubics q d H E v) (r : ℤ) (large : 2 ≤ r) :
    let P := picardIntersection k q (𝟙 X) 3 d.le
    let A := H-E
    let D := H-r • E
    P ![A,D,D] < P ![A,A,D] := by
  obtain ⟨l,m,_⟩ := h.residual r
  exact lt_of_eq_of_lt m (lt_of_lt_of_eq (by nlinarith) l.symm)

/-- The curve-cut bound forces multiplicity exactly two, and forces
surjectivity numerically for the first restriction to the exceptional surface. -/
theorem Cubics.residual_equality (h : Cubics q d H E v) (r : ℤ) (large : 2 ≤ r)
    (lower : v ≤ 2 * sections q (H-E))
    (cost : sections q (H-E) ≤ sections q (H-r • E) + 6)
    (upper : 2 * sections q (H-r • E) ≤
      picardIntersection k q (𝟙 X) 3 d.le ![H-E,H-r • E,H-r • E] + 4) :
    r = 2 ∧ 2 * sections q (H-E) = v ∧ 2 * sections q (H-r • E) = v-12 := by
  have bound := (h.residual r).2.1
  change picardIntersection k q (𝟙 X) 3 d.le ![H-E,H-r • E,H-r • E] = v-4*r-2*r^2 at bound
  rw [bound] at upper
  have two : r = 2 := by
    by_contra ne
    have big : 3 ≤ r := by omega
    have sq : 9 ≤ r^2 := by nlinarith
    omega
  rw [two] at upper cost ⊢
  norm_num at upper
  exact ⟨rfl,by omega,by omega⟩

end FanoThreefolds.PanelE.GenusBound.Conic
