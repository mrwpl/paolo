import FanoThreefolds.NativeConnectedFamiliesIntersections
import FanoThreefolds.QuadricsConstruction
import FanoThreefolds.QuadricsDiagonalSmooth

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelF.API20261208
universe u
namespace FanoThreefolds.PanelF.ConnectedFamilies
attribute [local instance] MvPolynomial.gradedAlgebra
open FanoThreefolds.PanelF.SpecialFamilyComparison.GM (LineRing value)
open FanoThreefolds.PanelE.GenusFour
open CompletePencil MvPolynomial Stacks.ProjectiveChart
open scoped Pointwise
namespace TwoQuadrics
noncomputable section
variable {k : Type u} [Field k]

abbrev Rows (R : Type u) [CommRing R] := MovingCut.Forms R 5 (fun _ : Fin 2 => 2)
def valid (L : Rows k) := IsRegularQuadricPair (L 0) (L 1)

/-- The bounded resultant is taken against a cubic obtained by adjoining one
linear factor. Regularity after adjoining this factor implies regularity before. -/
def cert (R : Type u) [CommRing R] (L : Rows R) :=
  regularCoefficient (L 0).val (X 1 * (L 1).val)

theorem specialize (L : Rows (LineRing k)) (x : k) :
    cert k (atValue L x) = value x (cert (LineRing k) L) := by
  have eq := regularCoefficient_map (value x) (L 0).val (X 1 * (L 1).val)
  rw [map_mul,MvPolynomial.map_X] at eq
  exact eq

theorem test (L : Rows k) (h : cert k L ≠ 0) : valid L := by
  let F := L 0
  let G := L 1
  let R := MvPolynomial (Fin 6) k
  let H : polyGrading k 5 3 :=
    ⟨X 1 * G.val,(isHomogeneous_X k (1 : Fin 6)).mul
      ((mem_homogeneousSubmodule 2 _).mp G.property)⟩
  have reg : RingTheory.Sequence.IsRegular R [F.val,H.val] :=
    regularPair_of_regularCoefficient_ne_zero F H h
  have weak := reg.toIsWeaklyRegular
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at weak
  change RingTheory.Sequence.IsRegular R [F.val,G.val]
  constructor
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨weak.1,?_⟩
    intro x y e
    change G.val • x = G.val • y at e
    apply weak.2
    change (X 1 * G.val) • x = (X 1 * G.val) • y
    rw [mul_smul,mul_smul,e]
  · let ev : R →+* k := MvPolynomial.constantCoeff
    have zero (T : polyGrading k 5 2) : T.val ∈ RingHom.ker ev := by
      change T.val.coeff 0 = 0
      exact MvPolynomial.IsHomogeneous.coeff_eq_zero T.property (by simp)
    have proper : Ideal.ofList [F.val,G.val] ≤ RingHom.ker ev := by
      rw [Ideal.ofList_cons,Ideal.ofList_singleton,sup_le_iff,
        Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
      exact ⟨zero F,zero G⟩
    rw [Ideal.smul_eq_mul,Ideal.mul_top]
    exact fun e => (RingHom.ker_ne_top ev) (top_unique (e.le.trans proper))

abbrev reference (K : Type u) [Field K] : Rows K :=
  ![exampleQuadric K,diagonalQuadric (fun i => (i.val : K))]

/-- The added coordinate is identically one on the test line. There the first
quadric is X² + 1 and the second is one, as is the example cubic. -/
theorem reference_cert (k : Type u) [Field k] : cert k (reference k) ≠ 0 := by
  let line : MvPolynomial (Fin 6) k →+* Polynomial k :=
    (Polynomial.mapRingHom (eval (Pi.single (0 : Fin 5) (1 : k)))).comp (finSuccEquiv k 5).toRingHom
  have coord (i : Fin 5) : line (X i.succ) = if i = 0 then 1 else 0 := by
    change ((finSuccEquiv k 5) (X i.succ)).map (eval (Pi.single (0 : Fin 5) (1 : k))) = _
    rw [finSuccEquiv_X_succ,Polynomial.map_C,eval_X]
    by_cases e : i = 0
    · rw [e]; simp
    · simp [Pi.single_apply,e,Ne.symm e]
  have x1 : line (X 1) = 1 := by simpa using coord 0
  have cubic : linePolynomial (exampleCubic k).val = 1 := by
    change line (exampleCubic k).val = _
    rw [exampleCubic_val,map_sum,Finset.sum_eq_single (0 : Fin 5)]
    · rw [map_pow,coord]; simp
    · intro i _ hi
      simp [map_pow,coord,hi]
    · simp
  have quad : linePolynomial (X 1 * (diagonalQuadric (fun i => (i.val : k))).val) = 1 := by
    change line (X 1 * (∑ i : Fin 6, C (i.val : k) * X i ^ 2)) = _
    rw [map_mul,x1,one_mul,map_sum,Fin.sum_univ_succ]
    rw [Finset.sum_eq_single (0 : Fin 5)]
    · simp [map_mul,map_pow,coord,x1]
    · intro i _ hi
      simp [map_mul,map_pow,coord,hi]
    · simp
  have e := example_regularCoefficient k
  change regularCoefficient (exampleQuadric k).val
    (X 1 * (diagonalQuadric (fun i => (i.val : k))).val) ≠ 0
  rw [regularCoefficient,quad,← cubic]
  exact e.trans_ne one_ne_zero

set_option maxHeartbeats 600000 in
/-- The existence theorem for two quadrics is existential. Here the reference
point is fixed, so we apply the diagonal-coordinate minor criterion to these
particular six chart quotients. -/
private theorem chart (k : Type u) [Field k] [CharZero k] (j : Fin 6) :
    let F := diagonalQuadric (fun _ => (1:k))
    let G := diagonalQuadric (fun i => (i.val:k))
    Algebra.Smooth k (MvPolynomial (Fin 5) k ⧸ Ideal.span
      (Set.range ![dehomCoeff k j F,dehomCoeff k j G])) := by
  classical
  intro F G
  let v : Fin 2 → MvPolynomial (Fin 5) k := ![dehomCoeff k j F,dehomCoeff k j G]
  let I := Ideal.span (Set.range v)
  apply smooth_quotient_of_two_jacobian_minors v
  intro q
  let K := (MvPolynomial (Fin 5) k ⧸ I) ⧸ q.asIdeal
  let φ : MvPolynomial (Fin 5) k →+* K :=
    (Ideal.Quotient.mk q.asIdeal).comp (Ideal.Quotient.mk I)
  let σ : MvPolynomial (Fin 6) k →+* K := φ.comp (dehomCoeff k j)
  let ψ : k →+* K := σ.comp C
  letI : CharZero K := charZero_of_injective_ringHom ψ.injective
  let x (i : Fin 6) := σ (X i)
  let a (i : Fin 6) := (i.val : K)
  have hv (l : Fin 2) : φ (v l) = 0 := by
    change Ideal.Quotient.mk q.asIdeal (Ideal.Quotient.mk I (v l)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l)),map_zero]
  have diag (b : Fin 6 → k) : σ (diagonalQuadric b).val = ∑ i, ψ (b i) * x i ^ 2 := by
    change σ (∑ i, C (b i) * X i ^ 2) = _
    simp only [map_sum,map_mul,map_pow] <;> rfl
  have hf : ∑ i, x i ^ 2 = 0 := by
    have h := (diag (fun _ => (1:k))).symm.trans (show σ F.val = 0 from hv 0)
    simpa only [map_one,one_mul] using h
  have hg : ∑ i, a i * x i ^ 2 = 0 := by
    have h := (diag (fun i => (i.val:k))).symm.trans (show σ G.val = 0 from hv 1)
    simpa only [a,map_natCast] using h
  have hj : x j ≠ 0 := by
    change φ (dehomCoeff k j (X j)) ≠ 0
    rw [dehomCoeff_X_self,map_one]
    exact one_ne_zero
  obtain ⟨p,t,hp,ht,hpt,hn⟩ := diagonalQuadric_minor_coordinates a x
    (fun l m h => Fin.ext (Nat.cast_injective h)) hf hg j hj
  obtain ⟨b,rfl⟩ := (Fin.eq_self_or_eq_succAbove j p).resolve_left hp
  obtain ⟨c,rfl⟩ := (Fin.eq_self_or_eq_succAbove j t).resolve_left ht
  have bc : b ≠ c := fun eq => hpt (congrArg j.succAbove eq)
  let e : Fin 2 ↪ Fin 5 := ⟨![b,c],by
    intro l m h
    fin_cases l <;> fin_cases m <;> first | rfl | exact (bc h).elim | exact (bc h.symm).elim⟩
  have deriv (s : Fin 6 → k) (i : Fin 6) :
      pderiv i (diagonalQuadric s).val = C (s i) * (2 * X i) := by
    change pderiv i (∑ l, C (s l) * X l ^ 2) = _
    rw [map_sum,Finset.sum_eq_single i]
    · simp [pderiv_C_mul,pderiv_pow,pderiv_X]
    · intro l _ hl
      simp [pderiv_C_mul,pderiv_pow,pderiv_X,hl,Ne.symm hl]
    · simp
  have der (s : Fin 6 → k) (l : Fin 5) :
      φ (pderiv l (dehomCoeff k j (diagonalQuadric s).val)) =
        ψ (s (j.succAbove l)) * (2 * x (j.succAbove l)) := by
    rw [pderiv_dehomCoeff,deriv]
    change σ (C _ * (2 * X _)) = _
    simp only [map_mul,map_ofNat] <;> rfl
  have dF (l : Fin 5) : φ (pderiv l (dehomCoeff k j F.val)) = 2 * x (j.succAbove l) := by
    simpa only [map_one,one_mul] using der (fun _ => (1:k)) l
  have dG (l : Fin 5) : φ (pderiv l (dehomCoeff k j G.val)) =
      a (j.succAbove l) * (2 * x (j.succAbove l)) := by
    simpa only [a,map_natCast] using der (fun i => (i.val:k)) l
  refine ⟨e,fun bad => ?_⟩
  have zero : φ (pderiv b (dehomCoeff k j F.val) * pderiv c (dehomCoeff k j G.val) -
      pderiv b (dehomCoeff k j G.val) * pderiv c (dehomCoeff k j F.val)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr bad
  simp only [map_sub,map_mul,dF,dG] at zero
  apply mul_ne_zero (by norm_num : (4 : K) ≠ 0) hn
  linear_combination zero

variable [IsAlgClosed k] [CharZero k]

theorem literal (L : Rows k) :
    member L = model (quadricIdeal k (L 0) ⊔ quadricIdeal k (L 1)) := by
  rw [member,ideal_eq,pairSup] <;> rfl

theorem members (L : Rows k) (h : valid L) (s : Smooth (member L).map) :
    FanoMember (member L) := by
  rw [literal] at s ⊢
  let I := quadricIdeal k (L 0) ⊔ quadricIdeal k (L 1)
  obtain ⟨v,sm,_,hd,_,_,_,_,_,_,_,amp,_⟩ :=
    smoothTwoQuadricsStatement_proved k _ I.subschemeι (L 0) (L 1) h I.ker_subschemeι s
  exact ⟨v,sm,hd,amp⟩

theorem link (X : SchemeOverField k) (hx : DegreeFour X) :
    DeformationEquivalent X (member (reference k)) := by
  obtain ⟨Q,R,reg,ex⟩ := hx
  obtain ⟨e,sx,_⟩ := ex.canonical
  let A : Rows k := ![Q,R]
  have ra : member A = model (quadricIdeal k Q ⊔ quadricIdeal k R) := literal A
  rw [← ra] at e sx
  apply (deformation_iso_compatibility _ _ _ _ e (overIso_refl _)).2
  refine bridge A (reference k) rfl valid cert specialize test members reg sx (reference_cert k) ?_
  rw [literal]
  exact quadrics_smooth_of_chart_quotients (exampleQuadric k)
    (diagonalQuadric (fun i => (i.val:k))) (chart k)

theorem compare (X Z : SchemeOverField k) (hx : DegreeFour X) (hz : DegreeFour Z) :
    DeformationEquivalent X Z := by
  have rel := deformation_equivalence (k := k)
  exact rel.trans (link X hx) (rel.symm (link Z hz))

end
end TwoQuadrics
end FanoThreefolds.PanelF.ConnectedFamilies
