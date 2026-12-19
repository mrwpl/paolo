import FanoThreefolds.NativeGenusNineRecognitionCutDegree
import FanoThreefolds.NativeGenusNineRecognitionDegreeComponent

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition.Slice

open PanelG.RegularCut

attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
  cutBaseInvertible cutTwistInvertible MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} {N a : ℕ}

/-- The point of an irreducible component is given intrinsically by the
maximality of its integral closed subscheme in the scheme under study. -/
def Component (i : X ⟶ Space k N) [IsClosedImmersion i] (I : (Space k N).IdealSheafData) : Prop :=
  I ≤ i.ker ∧ ∀ (V : Scheme.{u}) (j : V ⟶ Space k N) [IsClosedImmersion j] [IsIntegral V],
    I ≤ j.ker → j.ker ≤ i.ker → j.ker = i.ker

theorem component_mass [IsIntegral X] (i : X ⟶ Space k N) [IsClosedImmersion i]
    (j : Z ⟶ Space k N) [IsClosedImmersion j]
    {d : ℕ} (dz : topologicalKrullDim Z = (d : WithBot ℕ∞))
    (pure : ∀ C : irreducibleComponents Z, topologicalKrullDim C.val = (d : WithBot ℕ∞))
    (le : j.ker ≤ i.ker) :
    ∃ (P : (Space k N).IdealSheafData) (dp : topologicalKrullDim P.subscheme = (d : WithBot ℕ∞)),
      IsIntegral P.subscheme ∧ j.ker ≤ P.subschemeι.ker ∧ P.subschemeι.ker ≤ i.ker ∧
      power P.subschemeι d dp.le ≤ power j d dz.le ∧
      (IsCohenMacaulay Z → power j d dz.le ≤ power P.subschemeι d dp.le → IsIntegral Z) := by
  let a := IsClosedImmersion.lift j i le
  have tr : a ≫ j = i := IsClosedImmersion.lift_fac j i le
  have amp := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k N)
  obtain ⟨P,dp,intP,hit,inc,deg,rig⟩ := degree_component (projToSpecCoeff k N) j
    (a (genericPoint X)) d dz pure (twistingSheaf (polyGrading k N) 1) amp
  letI := intP
  refine ⟨P,dp,intP,le_ker_of_range _ _ ?_,?_,deg,rig⟩
  · rw [P.range_subschemeι]
    exact inc.trans j.range_subset_ker_support
  · rw [P.ker_subschemeι]
    apply le_ker_of_generic
    rw [← tr]
    exact hit

set_option maxHeartbeats 460000 in
private theorem head_cut {n : ℕ} (I : (Space k N).IdealSheafData) (L : Fin (n+1) → polyGrading k N a) :
    sumCut I L = sumCut (I ⊔ equationIdeal (L 0)) (fun i : Fin n => L i.succ) := by
  unfold sumCut
  refine le_antisymm (sup_le (le_sup_left.trans le_sup_left) (iSup_le ?_))
    (sup_le (sup_le le_sup_left ((le_iSup (fun t : Fin (n+1) => equationIdeal (L t)) 0).trans le_sup_right)) (iSup_le ?_))
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact le_sup_right.trans le_sup_left
    · exact (le_iSup (fun t : Fin n => equationIdeal (L t.succ)) b).trans le_sup_right
  · intro a
    exact (le_iSup (fun t => equationIdeal (L t)) a.succ).trans le_sup_right

set_option maxHeartbeats 850000 in
/-- Descend through a component at each equation. The dimension bound
forces each step to be Cartier. The degree inequality requires no regularity,
and in the equality case it propagates Cohen--Macaulayness and integrality. -/
theorem rigidity (i : X ⟶ Space k N) [IsClosedImmersion i] [IsIntegral X]
    (dx : topologicalKrullDim X = 3) (a : ℕ) (ha : 0 < a) (n : ℕ) :
    ∀ {Z : Scheme.{u}} (j : Z ⟶ Space k N) [IsClosedImmersion j] [IsIntegral Z]
      {d : ℕ} (dz : topologicalKrullDim Z = (d : WithBot ℕ∞)) (_ : 3+n ≤ d)
      (L : Fin n → polyGrading k N a), Component i (sumCut j.ker L) →
      d = 3+n ∧ power i 3 dx.le ≤ (a : ℤ) ^ n * power j d dz.le ∧
        (IsCohenMacaulay Z → (a : ℤ) ^ n * power j d dz.le ≤ power i 3 dx.le →
          sumCut j.ker L = i.ker) := by
  induction n with
  | zero =>
    intro Z j _ _ d dz _ L c
    have h : sumCut j.ker L = j.ker := by simp [sumCut]
    rw [h] at c ⊢
    have eq := c.2 Z j le_rfl c.1
    obtain ⟨r,t⟩ := same_power i j eq (d := 3) dx dz
    rw [pow_zero,one_mul]
    exact ⟨r,t.ge,fun _ _ => eq⟩
  | succ n ih =>
    intro Z j _ _ d dz bound L c
    cases d with
    | zero => omega
    | succ d =>
      rw [head_cut] at c ⊢
      let l := L 0
      let b : Fin n → polyGrading k N a := fun a => L a.succ
      by_cases inside : equationIdeal (L 0) ≤ j.ker
      · rw [sup_eq_left.mpr inside] at c
        have eq := (ih j dz (by omega) b c).1
        omega
      let D := stepIdeal j l
      let m := D.subschemeι ≫ j
      have ker : m.ker = j.ker ⊔ equationIdeal (L 0) := step_kernel j l
      rw [← ker] at c ⊢
      have le : m.ker ≤ i.ker := le_sup_left.trans c.1
      letI : Nonempty D.subscheme := ⟨IsClosedImmersion.lift m i le (genericPoint X)⟩
      obtain ⟨dd,pure,cm,pow⟩ := cut_degree j l dz inside
      obtain ⟨P,dp,ip,pinc,ix,deg,rig⟩ := component_mass i m dd pure le
      letI := ip
      have cp : Component i (sumCut P.subschemeι.ker b) := by
        refine ⟨sup_le ix (le_sup_right.trans c.1),?_⟩
        intro V v _ _ h₁ h₂
        exact c.2 _ v ((sup_le_sup_right pinc _).trans h₁) h₂
      obtain ⟨eq,ge,_⟩ := ih P.subschemeι dp (by omega) b cp
      have pow' : (a : ℤ) ^ n * power m d dd.le =
          (a : ℤ) ^ (n + 1) * power j (d+1) dz.le := by
        rw [pow_succ,mul_assoc]
        exact congrArg ((a : ℤ) ^ n * ·) pow
      have pos : 0 < (a : ℤ) ^ n := pow_pos (by exact_mod_cast ha) _
      refine ⟨by omega,(ge.trans (mul_le_mul_of_nonneg_left deg pos.le)).trans_eq pow',?_⟩
      intro cz upper
      have low := pow'.le.trans upper
      letI : IsIntegral D.subscheme := rig (cm cz)
        (le_of_mul_le_mul_left (low.trans ge) pos)
      exact (ih m dd (by omega) b c).2.2 (cm cz) low

end FanoThreefolds.PanelE.GenusNineRecognition.Slice
