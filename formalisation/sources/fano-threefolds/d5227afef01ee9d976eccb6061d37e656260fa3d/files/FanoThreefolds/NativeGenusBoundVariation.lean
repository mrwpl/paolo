import FanoThreefolds.NativeGenusBoundConicIncidence
import FanoThreefolds.NativeGenusBoundConicRows
import FanoThreefolds.NativeGenusBoundMarkJets

/-! The infinitesimal motion of a parametrized plane conic extends to a
linear substitution of the ambient coordinates over the dual numbers.
The coefficient of the infinitesimal parameter has the original degree. -/

open MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {n : ℕ}

theorem inf_mul (a b : Inf R) :
    (a*b).snd = a.fst * b.snd + b.fst * a.snd := by
  rw [TrivSqZeroExt.snd_mul,op_smul_eq_smul] <;> rfl

def infPair {A : Type u} (a b : A) : Inf A := (a,b)

theorem inf_mul_map (g : R →+* S) (a b : Inf R) :
    g (a*b).snd = (infPair (g a.fst) (g a.snd) * infPair (g b.fst) (g b.snd)).snd := by
  have e : g (a*b).snd = g a.fst * g b.snd + g b.fst * g a.snd := by
    rw [inf_mul,map_add,map_mul,map_mul]
  exact e.trans (inf_mul (infPair (g a.fst) (g a.snd)) (infPair (g b.fst) (g b.snd))).symm

def infMap (g : R →ₐ[k] S) : Inf R →ₐ[k] Inf S where
  toFun a := (g a.fst,g a.snd)
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero g
    · exact map_zero g
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one g
    · exact map_zero g
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add g a.fst b.fst
    · exact map_add g a.snd b.snd
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul g a.fst b.fst
    · exact inf_mul_map g.toRingHom a b
  commutes' r := by
    apply TrivSqZeroExt.ext
    · exact g.commutes r
    · exact map_zero g

def perturb (M : Fin (n+1) → One k n) :
    MvPolynomial (Fin (n+1)) k →ₐ[k] Inf (MvPolynomial (Fin (n+1)) k) :=
  aeval (fun i => infPair (X i) (M i).val)

theorem perturb_fst (M : Fin (n+1) → One k n) (G : MvPolynomial (Fin (n+1)) k) :
    (perturb M G).fst = G := by
  let p := TrivSqZeroExt.fstHom k (MvPolynomial (Fin (n+1)) k) (MvPolynomial (Fin (n+1)) k)
  change p (perturb M G) = G
  exact (comp_aeval_apply (fun i => infPair (X i) (M i).val) p G).trans (aeval_X_left_apply G)

def variation (M : Fin (n+1) → One k n) (G : MvPolynomial (Fin (n+1)) k) := (perturb M G).snd

theorem variation_eval (M : Fin (n+1) → One k n) (p : Fin (n+1) → R)
    (G : MvPolynomial (Fin (n+1)) k) :
    aeval p (variation M G) =
      (aeval (fun i => infPair (p i) (aeval p (M i).val)) G).snd := by
  let φ := infMap (aeval (R := k) p)
  change (φ (perturb M G)).snd = _
  have eq : (fun i => φ (infPair (X i) (M i).val)) =
      (fun i => infPair (p i) (aeval p (M i).val)) := by
    funext i
    apply TrivSqZeroExt.ext
    · exact aeval_X p i
    · rfl
  have e := comp_aeval_apply (fun i => infPair (X i) (M i).val) φ G
  rw [eq] at e
  exact congrArg TrivSqZeroExt.snd e

private theorem var_mul (M : Fin (n+1) → One k n) {F G : MvPolynomial (Fin (n+1)) k}
    {a b : ℕ} (hf : F.IsHomogeneous a) (hg : G.IsHomogeneous b)
    (f : (variation M F).IsHomogeneous a) (g : (variation M G).IsHomogeneous b) :
    (variation M (F*G)).IsHomogeneous (a+b) := by
  unfold variation
  rw [map_mul,inf_mul,perturb_fst,perturb_fst,mul_comm G]
  exact (hf.mul g).add (f.mul hg)

private theorem var_pow (M : Fin (n+1) → One k n) (i : Fin (n+1)) (a : ℕ) :
    (variation M (X i ^ a)).IsHomogeneous a := by
  have h : (variation M (X i)).IsHomogeneous 1 := by
    rw [variation,perturb,aeval_X]
    exact (M i).property
  induction a with
  | zero =>
    rw [pow_zero,variation,map_one,TrivSqZeroExt.snd_one]
    exact isHomogeneous_zero _ _ _
  | succ a ih =>
    rw [pow_succ]
    exact var_mul M (isHomogeneous_X_pow (R := k) i a) (isHomogeneous_X k i) ih h

private theorem var_monomial (M : Fin (n+1) → One k n) (d : Fin (n+1) →₀ ℕ) (r : k) :
    (variation M (monomial d r)).IsHomogeneous d.degree := by
  induction d using Finsupp.induction with
  | zero =>
    change (variation M (C r)).IsHomogeneous 0
    rw [variation,perturb,aeval_C,TrivSqZeroExt.algebraMap_eq_inl',TrivSqZeroExt.snd_inl]
    exact isHomogeneous_zero _ _ _
  | single_add i a d _ _ ih =>
    rw [map_add,Finsupp.degree_single,monomial_single_add]
    exact var_mul M (isHomogeneous_X_pow (R := k) i a)
      (isHomogeneous_monomial r rfl) (var_pow M i a) ih

theorem variation_homogeneous (M : Fin (n+1) → One k n) {d : ℕ}
    {G : MvPolynomial (Fin (n+1)) k} (h : G.IsHomogeneous d) :
    (variation M G).IsHomogeneous d := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero =>
    rw [variation,map_zero,TrivSqZeroExt.snd_zero]
    exact isHomogeneous_zero _ _ _
  | add F G _ _ f g =>
    rw [variation,map_add,TrivSqZeroExt.snd_add]
    exact f.add g
  | monomial p r hr =>
    have eq : p.degree = d := by rw [Finsupp.degree_eq_weight_one,← Pi.one_def,hr]
    rw [← eq]
    exact var_monomial M p r

private def conicParam (k : Type u) [Field k] :
    MvPolynomial (Fin 3) k →ₐ[k] Polynomial k :=
  aeval ![1 + Polynomial.X^2,-Polynomial.X^2,Polynomial.X]

private theorem read_param (x y z : Fin (n+1) → k) (i : Fin (n+1)) :
    conicParam k (planeRows x y z i).val = binary x y z i := by
  rw [planeRows_val]
  change conicParam k ((X 0 + X 1) * C (x i) + (X 2 * C (y i) + (-X 1) * C (z i))) = _
  simp [conicParam,binary,Polynomial.algebraMap_eq]
  <;> ring

private theorem extend_row (x y z : Fin (n+1) → k)
    (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
    (u v w : Fin (n+1) → k) (i : Fin (n+1)) :
    ∃ L : One k n, aeval (binary x y z) L.val = binary u v w i ∧ aeval x L.val = u i := by
  obtain ⟨L,hL⟩ := linearPart_surjective _ span (planeRows u v w i)
  have h : aeval (fun j => (planeRows x y z j).val) L.val = (planeRows u v w i).val :=
    congrArg Subtype.val hL
  have eq := congrArg (conicParam k) h
  rw [comp_aeval_apply,show (fun j => conicParam k (planeRows x y z j).val) =
    binary x y z from funext (read_param x y z),read_param] at eq
  refine ⟨L,eq,?_⟩
  have atZero := congrArg (Polynomial.aeval (0 : k)) eq
  have val (X Y Z : Fin (n+1) → k) (j) :
      Polynomial.aeval (0 : k) (binary X Y Z j) = X j := by simp [binary]
  rw [comp_aeval_apply,show (fun j => Polynomial.aeval (0 : k) (binary x y z j)) = x from
    funext (val x y z),val] at atZero
  exact atZero

private def parameterMap (k : Type u) [Field k] : Polynomial (Inf k) →ₐ[k] Inf (Polynomial k) :=
  Polynomial.aevalTower (infMap (Polynomial.CAlgHom : k →ₐ[k] Polynomial k))
    (TrivSqZeroExt.inl Polynomial.X)

private theorem parameter_values (u v w : Fin (n+1) → Inf k) (i : Fin (n+1)) :
    parameterMap k (binary u v w i) =
      ((binary (fun i => (u i).fst) (fun i => (v i).fst) (fun i => (w i).fst) i,
        binary (fun i => (u i).snd) (fun i => (v i).snd) (fun i => (w i).snd) i) :
          Inf (Polynomial k)) := by
  simp only [parameterMap,binary,map_add,map_mul,map_pow,Polynomial.aevalTower_X,
    Polynomial.aevalTower_C,pow_two]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_mk]
    rfl
  · simp only [TrivSqZeroExt.snd_add,inf_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_mk,mul_zero,add_zero]
    rfl

set_option maxHeartbeats 400000 in
/-- Each lifted motion comes from a linear perturbation of ambient
coordinates whose variation kills all the input equations on the conic. -/
theorem moving_substitution {A : Type u} [CommRing A] [Algebra k A]
    (S : Set (MvPolynomial (Fin (n+1)) k)) (p : Fin (n+1) → A)
    (x y z : Fin (n+1) → k) (span : Submodule.span k (Set.range (planeRows x y z)) = ⊤)
    (ρ : A →ₐ[k] k) (acts : ∀ i, ρ (p i) = x i) (move : Moves S p ρ y z)
    (α : A →ₐ[k] Inf k) (res : ∀ a, (α a).fst = ρ a) :
    ∃ M : Fin (n+1) → One k n, (∀ i, aeval x (M i).val = (α (p i)).snd) ∧
      ∀ F ∈ S, aeval (binary x y z) (variation M F) = 0 := by
  obtain ⟨v,w,hv,hw,hit⟩ := move (Inf k) (residue k) (residue_nil k) α res
  let u (i : Fin (n+1)) := α (p i)
  let u' (i) := (u i).snd
  let v' (i) := (v i).snd
  let w' (i) := (w i).snd
  choose M eq h using extend_row x y z span u' v' w'
  refine ⟨M,h,fun F mem => ?_⟩
  have cmp : (fun i => parameterMap k (binary u v w i)) =
      (fun i => infPair (binary x y z i) (aeval (binary x y z) (M i).val)) := by
    funext i
    rw [parameter_values,show (fun i => (u i).fst) = x from funext fun i => (res (p i)).trans (acts i),
      show (fun i => (v i).fst) = y from funext hv,
      show (fun i => (w i).fst) = z from funext hw,eq,infPair]
  have hF : aeval (binary u v w) F = 0 := hit F mem
  have val := (comp_aeval_apply (binary u v w) (parameterMap k) F).symm.trans
    ((congrArg (parameterMap k) hF).trans (map_zero (parameterMap k)))
  rw [cmp] at val
  rw [variation_eval,val,TrivSqZeroExt.snd_zero]

end
end FanoThreefolds.PanelE.GenusBound.Conic
