import RationalCurves.EtaleJetLift
import RationalCurves.DirectedJetCharts

/-! Evaluation of regular functions on an étale lift is compatible with
truncating the input coordinates. No polynomial expression for the regular
function in the coordinates is required. -/

open Polynomial
namespace RationalCurves.Jets
noncomputable section

variable {R A B J : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FormallyEtale A B] {k : ℕ}

theorem lifts_agree (g h : B →+* Trunc R (k+1))
    (hc : ∀ a, g (algebraMap A B a) = h (algebraMap A B a))
    (hz : ∀ b, atZero k (g b) = atZero k (h b)) : g = h := by
  let f := h.comp (algebraMap A B)
  let s := (atZero k).comp h
  have u := etale_lift f s (fun _ => rfl)
  exact u.unique ⟨hc,hz⟩ ⟨fun _ => rfl, fun _ => rfl⟩

def representative (p : Trunc R (k+1)) : R[X] := (existsUnique_rep p).exists.choose

theorem reduce_rep (p : Trunc R (k+1)) : reduce (k+1) (representative p) = p :=
  (existsUnique_rep p).exists.choose_spec.2

/-- Truncation agreement for the polynomial representative of a value
of any element of the coordinate ring B of the étale neighbourhood. -/
theorem reg_compatible (f : (J → R[X]) → A →+* R[X])
    (hf : ∀ n (w v : J → R[X]), (∀ j, reduce n (w j) = reduce n (v j)) →
      ∀ a, reduce n (f w a) = reduce n (f v a))
    (g : (J → R[X]) → B →+* Trunc R (k+1))
    (hg : ∀ w a, g w (algebraMap A B a) = reduce (k+1) (f w a))
    (hz : ∀ w v b, atZero k (g w b) = atZero k (g v b))
    (n : ℕ) (w v : J → R[X]) (hw : ∀ j, reduce n (w j) = reduce n (v j)) (b : B) :
    reduce n (representative (g w b)) = reduce n (representative (g v b)) := by
  rcases le_total (k+1) n with hn | hn
  · have eq : g w = g v := lifts_agree (A := A) _ _ (fun a => by
      rw [hg,hg]; exact weaken (hf n w v hw a) hn) (hz w v)
    rw [eq]
  cases n with
  | zero => exact agree_iff.mpr fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n =>
    have eq : (cut hn).comp (g w) = (cut hn).comp (g v) := by
      apply lifts_agree (A := A)
      · intro a
        rw [RingHom.comp_apply, RingHom.comp_apply, hg, hg, cut_reduce, cut_reduce]
        exact hf _ w v hw _
      · intro x
        rw [RingHom.comp_apply, RingHom.comp_apply, atZero_cut, atZero_cut, hz w v]
    rw [← cut_reduce hn, ← cut_reduce hn (representative (g v b)), reduce_rep, reduce_rep]
    exact RingHom.congr_fun eq b

/-- The normalisation is only needed to define the right hand side away
from centred transverse inputs. It is the identity on every solution. -/
def centre (p : R[X]) : R[X] := p - C (p.coeff 0)

theorem centre_at_zero (p : R[X]) : (centre p).coeff 0 = 0 := by
  simp [centre]

theorem centre_compatible {n : ℕ} {p q : R[X]} (h : reduce n p = reduce n q) :
    reduce n (centre p) = reduce n (centre q) := by
  cases n with
  | zero => exact agree_iff.mpr fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n =>
    rw [centre, centre, map_sub, map_sub, h, agree_iff.mp h 0 (Nat.succ_pos n)]

variable {D I : Type*} [CommRing D] (φ : D →+* R) (u : Based (0 : I → R) k)

def chartMap (w : J → R[X]) : MvPolynomial (I ⊕ J) D →+* R[X] :=
  MvPolynomial.eval₂Hom (C.comp φ) (Sum.elim u.poly (fun j => centre (w j)))

theorem chartMap_zero (w : J → R[X]) (p : MvPolynomial (I ⊕ J) D) :
    atZero k (reduce (k+1) (chartMap φ u w p)) = MvPolynomial.eval₂Hom φ 0 p := by
  have h : constantCoeff.comp (C.comp φ) = φ := by ext; simp
  have e : (fun x => constantCoeff (Sum.elim u.poly (fun j => centre (w j)) x)) = 0 := by
    funext x
    change (Sum.elim u.poly (fun j => centre (w j)) x).coeff 0 = 0
    cases x with
    | inl i => exact u.centre i
    | inr j => exact centre_at_zero _
  change constantCoeff (chartMap φ u w p) = _
  rw [chartMap, MvPolynomial.map_eval₂Hom, e, h]

theorem chartMap_compatible (n : ℕ) (w v : J → R[X])
    (h : ∀ j, reduce n (w j) = reduce n (v j)) (p : MvPolynomial (I ⊕ J) D) :
    reduce n (chartMap φ u w p) = reduce n (chartMap φ u v p) := by
  have e : (fun x => reduce n (Sum.elim u.poly (fun j => centre (w j)) x)) =
      (fun x => reduce n (Sum.elim u.poly (fun j => centre (v j)) x)) := by
    funext x
    cases x with
    | inl i => rfl
    | inr j => exact centre_compatible (h j)
  rw [chartMap, chartMap, MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom, e]

end
end RationalCurves.Jets
