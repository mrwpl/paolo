import RationalCurves.JetTerms

/-! The k blocks of a tuple with prescribed centre are represented by a
polynomial algebra over any base ring. -/

open Polynomial
namespace RationalCurves.Jets
noncomputable section
set_option maxHeartbeats 600000

variable {R S D I : Type*} [CommRing R] [CommRing S] [CommRing D] {k : ℕ}

def raw (k : ℕ) (s : I → D) (i : I) : Trunc (Parameters k I D) (k+1) :=
  reduce (k+1) (((blockEquiv (fun j => MvPolynomial.C (s j)) k).symm
    (fun q j => MvPolynomial.X (q,j))).poly i)

def block (x : I → Trunc R (k+1)) (a : Fin k × I) := term (x a.2) a.1.succ

theorem block_push (f : R →+* S) (x : I → Trunc R (k+1)) (a : Fin k × I) :
    block (push f (k+1) ∘ x) a = f (block x a) := term_push _ _ _

theorem block_raw (s : I → D) (a : Fin k × I) :
    block (raw k s) a = MvPolynomial.X a := by
  rw [block,raw,term_reduce]
  exact congrFun (congrFun ((blockEquiv (fun j => MvPolynomial.C (s j)) k).apply_symm_apply
    (fun q j => MvPolynomial.X (q,j))) a.1) a.2

theorem raw_zero (s : I → D) (i : I) :
    atZero k (raw k s i) = MvPolynomial.C (s i) := by
  rw [raw,atZero_reduce]
  exact Based.centre _ _

theorem tuple_ext {x y : I → Trunc R (k+1)} (h : ∀ i, atZero k (x i) = atZero k (y i))
    (e : ∀ a, block x a = block y a) : x = y := by
  funext j
  apply term_ext
  refine Fin.cases ?_ (fun a => e (a,j))
  rw [term_center,term_center,h]

def record (α : D →+* R) (x : I → Trunc R (k+1)) :
    Parameters k I D →+* R := MvPolynomial.eval₂Hom α (block x)

theorem record_C (α : D →+* R) (x : I → Trunc R (k+1)) (d : D) :
    record α x (MvPolynomial.C d) = α d := MvPolynomial.eval₂Hom_C _ _ _

theorem record_X (α : D →+* R) (x : I → Trunc R (k+1)) (a : Fin k × I) :
    record α x (MvPolynomial.X a) = block x a := MvPolynomial.eval₂Hom_X' _ _ _

theorem record_raw (s : I → D) (φ : Parameters k I D →+* R) :
    record (φ.comp MvPolynomial.C) (push φ (k+1) ∘ raw k s) = φ := by
  apply MvPolynomial.ringHom_ext
  · intro d
    exact record_C _ _ _
  · intro a
    rw [record_X,block_push,block_raw]

theorem solution (α : D →+* R) (s : I → D) (x : I → Trunc R (k+1))
    (h : ∀ j, atZero k (x j) = α (s j)) :
    push (record α x) (k+1) ∘ raw k s = x := by
  apply tuple_ext
  · intro j
    rw [Function.comp_apply,zero_push,raw_zero,record_C,h]
  · intro a
    rw [block_push,block_raw,record_X]

end
end RationalCurves.Jets
