import FanoThreefolds.NativeGenusBoundConicFrame

/-! The normalized parametrization sends parameter zero to the given
mark. It cuts out exactly the homogeneous equations of the given curve. -/

open Polynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open Projection

variable {k R K : Type u} [Field k] [CommRing R] [Field K] {n : ℕ}

noncomputable def binary (x y z : Fin (n+1) → R) (i : Fin (n+1)) : R[X] :=
  C (x i) + Polynomial.X * C (y i) + Polynomial.X^2 * C (z i)

def minor (a i j : Fin (n+1)) (x y z : Fin (n+1) → R) : R :=
  (y i - y a * x i) * (z j - z a * x j) - (y j - y a * x j) * (z i - z a * x i)

private theorem minor_nonzero (a i j : Fin (n+1)) (x b c : Fin (n+1) → k)
    (xa : x a = 1) (ba : b a = 0) (ca : c a = 0)
    (bi : b i = 1) (ci : c i = 0) (cj : c j = 1)
    (p q l : k) (nl : l ≠ 0) :
    minor a i j x (fun t => p * x t + l * b t) (fun t => q * x t + l * c t) ≠ 0 := by
  suffices minor a i j x (fun t => p * x t + l * b t) (fun t => q * x t + l * c t) =
      l^2 from fun h => pow_ne_zero 2 nl (this.symm.trans h)
  simp only [minor,xa,ba,ca,bi,ci,cj]
  ring

private theorem normalize_relation [Algebra k R]
    (r s : R) (D Q B E : k) (nq : Q ≠ 0)
    (rel : s * algebraMap k R D +
      (r^2 * algebraMap k R Q + r*s * algebraMap k R B + s^2 * algebraMap k R E) = 0) :
    r^2 + r*s * algebraMap k R (B/Q) + s^2 * algebraMap k R (E/Q) =
      s * algebraMap k R (-D/Q) := by
  let f := algebraMap k R
  have eq : r^2 * f Q + r*s * f B + s^2 * f E = s * f (-D) := by
    rw [map_neg,mul_neg]
    exact eq_neg_of_add_eq_zero_right rel
  have scale (x : k) : f (x/Q) * f Q = f x := by rw [← map_mul,div_mul_cancel₀ _ nq]
  have unit : IsUnit (f Q) := (isUnit_iff_ne_zero.mpr nq).map f
  apply unit.mul_left_inj.mp
  change (r^2 + r*s * f (B/Q) + s^2 * f (E/Q)) * f Q = s * f (-D/Q) * f Q
  rw [add_mul,add_mul,mul_assoc (r*s),mul_assoc (s^2),mul_assoc s,scale,scale,scale]
  exact eq

private theorem pencil_values (r s p q l : K) (nr : r ≠ 0) (ns : s ≠ 0) (nl : l ≠ 0)
    (rel : r^2 + r*s*p + s^2*q = s*l) :
    ∃ m : K, m ≠ 0 ∧ ∀ x b c : K,
      x + (s/r) * (p*x + l*b) + (s/r)^2 * (q*x + l*c) =
        m * (x + (r*b + s*c)) := by
  let t := s/r
  let m := 1 + t*p + t^2*q
  have rt : t*r = s := div_mul_cancel₀ _ nr
  have mr : m*r = t*l := by
    apply mul_right_cancel₀ nr
    calc
      m*r*r = r^2 + r*(t*r)*p + (t*r)^2*q := by unfold m; ring
      _ = s*l := by rw [rt,rel]
      _ = t*l*r := by rw [← rt]; ring
  have ms : m*s = t^2*l := by
    calc
      m*s = t*(m*r) := by rw [← rt]; ring
      _ = t^2*l := by rw [mr]; ring
  have nz : m ≠ 0 := left_ne_zero_of_mul (show m*r ≠ 0 from mr.symm ▸
    (mul_ne_zero (div_ne_zero ns nr) nl : t*l ≠ 0))
  refine ⟨m,nz,fun x b c => ?_⟩
  change x + t * (p*x + l*b) + t^2 * (q*x + l*c) = _
  rw [mul_add m x,mul_add m (r*b),← mul_assoc m r,← mul_assoc m s,mr,ms]
  unfold m
  ring

private theorem homogeneous_agreement [Algebra k R] [Algebra k K]
    (φ : R →ₐ[k] K) (inj : Function.Injective φ)
    (w : Fin (n+1) → R) (v : Fin (n+1) → k[X])
    (t m : K) (tr : Transcendental k t) (nm : m ≠ 0)
    (coordinates : ∀ i, Polynomial.aeval t (v i) = m * φ (w i))
    (d : ℕ) (G : polyGrading k n d) :
    MvPolynomial.aeval v G.val = 0 ↔ MvPolynomial.aeval w G.val = 0 := by
  let ev : k[X] →ₐ[k] K := Polynomial.aeval t
  have mono : Function.Injective ev := transcendental_iff_injective.mp tr
  have eq : ev (MvPolynomial.aeval v G.val) = m^d * φ (MvPolynomial.aeval w G.val) := by
    rw [MvPolynomial.comp_aeval_apply,MvPolynomial.comp_aeval_apply]
    have cv : (fun i => ev (v i)) = (fun i => m * φ (w i)) := funext coordinates
    rw [cv]
    exact Stacks.AlgebraicGeometry.PolyChart.eval₂_mul_left_of_isHomogeneous
      (algebraMap k K) (fun i => φ (w i)) m G.property
  rw [← map_eq_zero_iff ev mono,eq,mul_eq_zero,or_iff_right (pow_ne_zero _ nm),
    map_eq_zero_iff φ inj]

variable [Algebra k R] [IsDomain R]

set_option maxHeartbeats 500000 in
/-- Equality in every homogeneous degree, retaining the exact marked
vector and a nonzero three-by-three minor of the three columns. -/
theorem parametrization [IsAlgClosed k] {a i j : Fin (n+1)}
    {x b c : Fin (n+1) → k} {δ : Fin (n+1) → R} {r s : R} {F : polyGrading k n 2}
    (frame : Adapted a i j x b c δ r s F) (xa : x a = 1) :
    ∃ y z : Fin (n+1) → k, minor a i j x y z ≠ 0 ∧
      ∀ (d : ℕ) (G : polyGrading k n d), MvPolynomial.aeval (binary x y z) G.val = 0 ↔
        MvPolynomial.aeval (fun t => algebraMap k R (x t) + δ t) G.val = 0 := by
  let D := directional x c F.val
  let Q := MvPolynomial.aeval b F.val
  let B := directional b c F.val
  let E := MvPolynomial.aeval c F.val
  let p := B/Q
  let q := E/Q
  let l := -D/Q
  have nl : l ≠ 0 := div_ne_zero (neg_ne_zero.mpr frame.transverse) frame.tangentSquare
  have ns : s ≠ 0 := fun h => frame.notScalar 0 ((zero_smul k r).trans h.symm)
  let y (t) := p * x t + l * b t
  let z (t) := q * x t + l * c t
  refine ⟨y,z,minor_nonzero a i j x b c xa frame.atMark.1 frame.atMark.2 frame.first.1
    frame.first.2 frame.second p q l nl,?_⟩
  let L := FractionRing R
  let φ := IsScalarTower.toAlgHom k R L
  have inj : Function.Injective φ := IsFractionRing.injective R L
  have rel := congrArg φ (normalize_relation r s D Q B E frame.tangentSquare frame.relation)
  simp only [map_add,map_mul,map_pow,AlgHom.commutes] at rel
  obtain ⟨m,nm,vals⟩ := pencil_values (φ r) (φ s)
    (algebraMap k L p) (algebraMap k L q) (algebraMap k L l)
    ((map_ne_zero_iff _ inj).mpr frame.firstNe) ((map_ne_zero_iff _ inj).mpr ns)
    ((map_ne_zero_iff _ (algebraMap k L).injective).mpr nl) rel
  let t := φ s / φ r
  have tr : Transcendental k t := transcendental_slope r s frame.firstNe frame.notScalar
  refine homogeneous_agreement φ inj (fun o => algebraMap k R (x o) + δ o)
    (binary x y z) t m tr nm ?_
  intro o
  rw [← frame.coordinates o]
  simp only [binary,y,z,map_add,map_mul,map_pow,aeval_C,aeval_X,AlgHom.commutes]
  exact vals (algebraMap k L (x o)) (algebraMap k L (b o)) (algebraMap k L (c o))

end FanoThreefolds.PanelE.GenusBound.Conic
