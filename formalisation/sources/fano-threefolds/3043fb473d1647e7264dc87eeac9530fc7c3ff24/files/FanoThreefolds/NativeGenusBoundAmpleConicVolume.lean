import FanoThreefolds.NativeGenusBoundConicNef
import FanoThreefolds.NativeGenusBoundConicCost
import FanoThreefolds.NativeGenusBoundResidualRank

/-! The conic blowup in the ample case. Cubes bound the multiplicity
of a pencil. Exact costs and primitive product ranks leave two volumes. -/

open AlgebraicGeometry CategoryTheory
open Stacks.Divisors (IsEffectiveCartierDivisor picardClass)
open Stacks.Picard (schemePullbackClassHom)
open MMP.Mori (IsNef)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
open LowGenus Flag Point Products

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Numerical conclusions with the actual divisor, intersection pairing,
cohomology spaces and multiplication on sections still specified. -/
structure AmpleConicData (q : X ⟶ Spec (.of k)) [IsProjectiveVariety k q] [Smooth q]
    [IsProper q] (dx : topologicalKrullDim X = 3) (D : X.IdealSheafData)
    [IsEffectiveCartierDivisor D] (H : X.picardGroup) (v : ℤ) : Prop where
  ample : letI := PanelG.threefoldAnticanonicalInvertible q dx
          Scheme.Modules.IsAmple X (sheafDual (canonicalBundle q))
  scroll : ScrollSystem q D H
  cubic : Cubics q dx H (picardClass D) v
  base : IsNef k q (picardRep H)
  pencils : ResidualNef q H (picardClass D)
  first : 2 * sections q H = v+6
  second : 2 * sections q ((2 : ℤ) • H) = 5*v+10
  products : ∀ r : ℕ,
    let t := H - (r : ℤ) • picardClass D
    ProductIdentity (productMap q (picardRep t)) ∧
      (4 ≤ sections q t → 4 * sections q t - 6 ≤ sections q ((2 : ℤ) • t))

variable {q : X ⟶ Spec (.of k)} [IsProjectiveVariety k q] [Smooth q] [IsProper q]
    {dx : topologicalKrullDim X = 3} {D : X.IdealSheafData} [IsEffectiveCartierDivisor D]
    {H : X.picardGroup} {v : ℤ}

theorem AmpleConicData.cube_bound (h : AmpleConicData q dx D H v)
    (r : ℕ) (nef : IsNef k q (picardRep (H - (r : ℤ) • picardClass D))) :
    6*(r : ℤ)^2 ≤ v := by
  let t := H - (r : ℤ) • picardClass D
  let M := picardRep t
  letI : Stacks.Ample.IsInvertibleModule X M := isInvertible_picardRep t
  have cls : pointLineClass M = t := picardClass_picardRep t
  have pos : 0 ≤ cube q dx (pointLineClass M) := nef_cube q dx M nef
  have eq : cube q dx t = v - 6*(r : ℤ)^2 := by
    have e := h.cubic.volume 1 r
    rw [one_smul,one_pow,one_mul,mul_one] at e
    exact e
  rw [cls,eq] at pos
  exact sub_nonneg.mp pos

theorem AmpleConicData.multiplicity_nef (h : AmpleConicData q dx D H v)
    (r : ℕ) (cost : 3*(r : ℤ)*((r : ℤ)+1) ≤ v+2) :
    IsNef k q (picardRep (H - (r : ℤ) • picardClass D)) := by
  apply h.pencils r
  have bound := (conic_cost_formula q D H h.scroll 1 (by decide) r).1
  change 2 * sections q ((1 : ℤ) • H) ≤
    2 * sections q ((1 : ℤ) • H - (r : ℤ) • picardClass D) +
    (2 * 1 + 1)*(r : ℤ)*((r : ℤ)+1) at bound
  rw [one_smul] at bound
  linarith only [h.first,cost,bound]

variable [IsAlgClosed k] [CharZero k]

theorem AmpleConicData.twist_ranks (h : AmpleConicData q dx D H v)
    (r : ℕ) (cost : 3*(r : ℤ)*((r : ℤ)+1) ≤ v+2) (a : ℕ) :
    let t := H - (r : ℤ) • picardClass D
    2 * sections q ((a : ℤ) • t) =
      2 * sections q ((a : ℤ) • H) - (2*(a : ℤ)+1)*((a : ℤ)*r)*((a : ℤ)*r+1) ∧
    sections (D.subschemeι ≫ q) (schemePullbackClassHom D.subschemeι ((a : ℤ) • t)) =
      (2*(a : ℤ)+1)*((a : ℤ)*r+1) := by
  intro t
  have van := adjacent_vanishing q dx h.ample H (picardClass D) r a h.base (h.multiplicity_nef r cost)
  have eq : (a : ℤ) • t = (a : ℤ) • H - ((a*r : ℕ) : ℤ) • picardClass D := by
    dsimp only [t]
    rw [smul_sub,smul_smul,Nat.cast_mul]
  have count := (conic_cost_formula q D H h.scroll a (by omega) (a*r)).2 van
  have cut := (scroll_layer q D H h.scroll a (by omega) (a*r)).2 van
  rw [eq]
  constructor
  · rw [eq_sub_iff_add_eq]
    push_cast at count ⊢
    exact count.symm
  · push_cast at cut ⊢
    exact cut

theorem AmpleConicData.two_ranks (h : AmpleConicData q dx D H v)
    (r : ℕ) (cost : 3*(r : ℤ)*((r : ℤ)+1) ≤ v+2) :
    let t := H - (r : ℤ) • picardClass D
    2 * sections q t = v+6 - 3*(r : ℤ)*((r : ℤ)+1) ∧
    2 * sections q ((2 : ℤ) • t) = 5*v+10 - 10*(r : ℤ)*(2*(r : ℤ)+1) ∧
    sections (D.subschemeι ≫ q) (schemePullbackClassHom D.subschemeι t) = 3*((r : ℤ)+1) ∧
    sections (D.subschemeι ≫ q) (schemePullbackClassHom D.subschemeι ((2 : ℤ) • t)) =
      5*(2*(r : ℤ)+1) := by
  obtain ⟨first,cut⟩ := h.twist_ranks r cost 1
  obtain ⟨second,square⟩ := h.twist_ranks r cost 2
  simp only [Nat.cast_one,one_mul] at first cut
  simp only [Nat.cast_ofNat,h.second] at second square
  let T := H - (r : ℤ) • picardClass D
  have et : T = (1 : ℤ) • T := (one_smul ℤ T).symm
  have eh : 2 * sections q ((1 : ℤ) • H) = v+6 :=
    (congrArg (fun x => 2 * sections q x) (one_smul ℤ H)).trans h.first
  rw [eh] at first
  refine ⟨?_,?_,?_,?_⟩
  · refine Eq.trans (congrArg (fun x => 2 * sections q x) et) (first.trans ?_)
    ring
  · exact second.trans (by ring)
  · refine Eq.trans (congrArg (fun x => sections (D.subschemeι ≫ q)
      (schemePullbackClassHom D.subschemeι x)) et) (cut.trans ?_)
    ring
  · exact square.trans (by ring)

theorem AmpleConicData.product_test (h : AmpleConicData q dx D H v)
    (r : ℕ) (cost : 3*(r : ℤ)*((r : ℤ)+1)+2 ≤ v) :
    8*(r : ℤ)^2-2*(r : ℤ)+2 ≤ v := by
  obtain ⟨first,second,_⟩ := h.two_ranks r (by omega)
  have enough : 4 ≤ sections q (H - (r : ℤ) • picardClass D) := by linarith only [first,cost]
  have bound := (h.products r).2 enough
  linarith only [first,second,bound]

/-- Once order three passes the rank test, its lower bound supplies
the next test indefinitely. -/
private theorem no_large_volume (test : ∀ r : ℕ,
    3*(r : ℤ)*((r : ℤ)+1)+2 ≤ v → 8*(r : ℤ)^2-2*(r : ℤ)+2 ≤ v)
    (large : 38 ≤ v) : False := by
  have all (r : ℕ) (hr : 3 ≤ r) : 3*(r : ℤ)*((r : ℤ)+1)+2 ≤ v := by
    induction r, hr using Nat.le_induction with
    | base => norm_num; exact large
    | succ r hr ih =>
      have bound := test r ih
      push_cast
      have h : 0 ≤ (r : ℤ) - 3 := by omega
      linarith only [bound,h,sq_nonneg ((r : ℤ)-3)]
  have hi := all v.toNat (by omega)
  rw [show (v.toNat : ℤ) = v by omega] at hi
  linarith only [hi,large,sq_nonneg v]

theorem AmpleConicData.volume_pair (h : AmpleConicData q dx D H v) (lo : 18 ≤ v) :
    v = 30 ∨ v = 32 := by
  have a : 24 ≤ v := by
    have e := h.cube_bound 2 (h.multiplicity_nef 2 (by norm_num; omega))
    norm_num at e
    exact e
  have low : 30 ≤ v := by
    have e := h.product_test 2 (by norm_num; omega)
    norm_num at e
    exact e
  have high : v < 38 := lt_of_not_ge (no_large_volume h.product_test)
  have gap : 34 ≤ v → 54 ≤ v := by
    intro hv
    have e := h.cube_bound 3 (h.multiplicity_nef 3 (by norm_num; omega))
    norm_num at e
    exact e
  have parity := h.first
  omega

end FanoThreefolds.PanelE.GenusBound.Conic
