import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.GenerationMembers

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor)

universe u v
namespace FanoThreefolds.PanelE.GenusTenRecognition.Slice

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem productCartier {X : Scheme.{u}} {ι : Type v}
    (D : ι → X.IdealSheafData) (eff : ∀ i, IsEffectiveCartierDivisor (D i))
    (indices : Finset ι) : IsEffectiveCartierDivisor (∏ i ∈ indices, D i) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
    infer_instance
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact Stacks.Divisors.IsEffectiveCartierDivisor.mul _ _ (h := eff i) (h' := ih)

private theorem peelIntegralCartier {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] [IsProper s]
    (D : X.IdealSheafData) (eff : IsEffectiveCartierDivisor D) (hne : D ≠ 1) :
    ∃ P R : X.IdealSheafData, IsIntegral P.subscheme ∧ IsEffectiveCartierDivisor P ∧
      IsEffectiveCartierDivisor R ∧ D = P * R := by
  classical
  obtain ⟨a,prod⟩ := generationMemberPrimeFactors s D eff
  have nonzero : a ≠ 0 := by
    intro h
    exact hne (by simpa only [h, Finsupp.prod_zero_index] using prod)
  obtain ⟨P,hP⟩ := Finsupp.support_nonempty_iff.mpr nonzero
  let Pr := {P : X.IdealSheafData // IsIntegral P.subscheme ∧ IsEffectiveCartierDivisor P}
  let term (i : Pr) : X.IdealSheafData := i.val ^ a i
  let rest := ∏ i ∈ a.support.erase P, term i
  letI pEff : IsEffectiveCartierDivisor P.val := P.property.2
  letI rEff : IsEffectiveCartierDivisor rest :=
    productCartier term (fun i => by
      letI : IsEffectiveCartierDivisor i.val := i.property.2
      exact Stacks.Divisors.IsEffectiveCartierDivisor.pow i.val (a i)) _
  have pos : a P ≠ 0 := Finsupp.mem_support_iff.mp hP
  let n := a P - 1
  have hn : a P = n + 1 := by dsimp [n]; omega
  refine ⟨P.val, P.val ^ n * rest, P.property.1, pEff, inferInstance, ?_⟩
  have rem : term P * rest = a.prod (fun i n => i.val ^ n) :=
    Finset.mul_prod_erase a.support term hP
  refine prod.trans (rem.symm.trans ?_)
  change P.val ^ a P * rest = P.val * (P.val ^ n * rest)
  rw [hn, pow_succ', mul_assoc]

private theorem noPositiveClassSplit {P : Type*} [AddCommGroup P]
    (h : P) (gen : Function.Surjective (zmultiplesHom P h)) (v : P →+ ℤ) {b c : P}
    (sum : b + c = h) (left : 0 < v b) (right : 0 < v c) : False := by
  obtain ⟨i,hi⟩ := gen b
  obtain ⟨j,hj⟩ := gen c
  change i • h = b at hi
  change j • h = c at hj
  have pos : 0 < v h := by rw [← sum, map_add]; omega
  have factor (n : ℤ) : v (n • h) = n * v h := by rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  have ip : 0 < i := pos_of_mul_pos_left (by rw [← factor,hi]; exact left) pos.le
  have jp : 0 < j := pos_of_mul_pos_left (by rw [← factor,hj]; exact right) pos.le
  have tot : i + j = (1 : ℤ) := by
    apply mul_right_cancel₀ pos.ne'
    rw [← factor,add_zsmul,hi,hj,sum,one_mul]
  omega

private theorem firstSlice {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    (hd : topologicalKrullDim X = 5) (D : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor D]
    (dD : topologicalKrullDim D.subscheme = 4) (L : Fin 5 → X.Modules)
    [hL : ∀ j, Stacks.Ample.IsInvertibleModule X (L j)]
    (e : L 0 ≅ Stacks.Divisors.divisorSheaf D) :
    picardIntersection k s (𝟙 X) 5 hd.le (fun j => X.picardClass (L j) (hL j)) =
      intersectionNumber k s D.subschemeι 4 dD.le (fun j => L j.succ) := by
  have cut := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 4 hd.le L D dD.le
    (((Scheme.Modules.pullbackId X).app _) ≪≫ e)
  exact (picardIntersection_picardClass k s (𝟙 X) 5 hd.le L).trans (by simpa only [Category.comp_id] using cut)

set_option maxHeartbeats 520000 in
/-- A nonempty effective Cartier factor has positive intersection with four copies of H. -/
private theorem positive_factor {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X] (hd : topologicalKrullDim X = 5)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H] (ample : Scheme.Modules.IsAmple X H)
    (B : X.IdealSheafData) [b : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (nonempty : (B.support : Set X).Nonempty) :
    0 < picardIntersection k s (𝟙 X) 5 hd.le
      ![Stacks.Divisors.picardClass B, X.picardClass H hH, X.picardClass H hH,
        X.picardClass H hH, X.picardClass H hH] := by
  letI : Nonempty B.subscheme := ⟨⟨_,nonempty.choose_spec⟩⟩
  have dim := topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s B b (d := 4) hd
  let L : Fin 5 → X.Modules := ![Stacks.Divisors.divisorSheaf B, H, H, H, H]
  letI hL (j : Fin 5) : Stacks.Ample.IsInvertibleModule X (L j) := by
    fin_cases j <;> dsimp [L] <;> infer_instance
  have eqn := firstSlice s hd B dim L (Iso.refl _)
  have e : (fun j => X.picardClass (L j) (hL j)) =
      ![Stacks.Divisors.picardClass B, X.picardClass H hH, X.picardClass H hH,
        X.picardClass H hH, X.picardClass H hH] := by
    funext j; fin_cases j <;> rfl
  rw [← e, eqn]
  apply intersectionNumber_pos k s B.subschemeι 4 dim
  intro j; fin_cases j <;> exact ample

set_option maxHeartbeats 500000 in
/-- Peel off a prime Cartier factor. Positivity forbids a nonempty
remainder for any nonempty member of the ample fivefold generator. -/
theorem primitive_member {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [IsProper s] [Smooth s] (dim : topologicalKrullDim X = 5)
    (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0)
    [Nonempty (zeroScheme X H (t.eval (op ⊤))).subscheme] :
    IsIntegral (zeroScheme X H (t.eval (op ⊤))).subscheme := by
  classical
  let D := zeroScheme X H (t.eval (op ⊤))
  let h := X.picardClass H invH
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  letI eff : IsEffectiveCartierDivisor D := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  have cl : Stacks.Divisors.picardClass D = h :=
    (X.picardClass_eq_iff _ _ _ _).2 ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection H t reg).symm⟩
  have hne : D ≠ 1 := by
    intro eq
    have h : (D.support : Set X).Nonempty := by
      obtain ⟨x⟩ := (inferInstance : Nonempty D.subscheme)
      exact ⟨_,x.2⟩
    have gone : D = ⊤ := eq.trans Scheme.IdealSheafData.one_eq_top
    simp [gone] at h
  obtain ⟨P,R,intP,effP,effR,split⟩ := peelIntegralCartier s D eff hne
  letI : IsIntegral P.subscheme := intP
  letI : IsEffectiveCartierDivisor P := effP
  letI : IsEffectiveCartierDivisor R := effR
  let pair := picardIntersection k s (𝟙 X) 5 dim.le
  let v := (pair.toLinearMap (fun _ => h) 0).toAddMonoidHom
  have ev (x : X.picardGroup) : v x = pair ![x,h,h,h,h] := by
    change pair (Function.update (fun _ => h) 0 x) = _
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have csum : Stacks.Divisors.picardClass P + Stacks.Divisors.picardClass R = h :=
    (Stacks.Divisors.picardClass_mul P R).symm.trans ((Stacks.Divisors.picardClass_congr split.symm).trans cl)
  have pp : 0 < v (Stacks.Divisors.picardClass P) := by
    rw [ev]
    exact positive_factor s dim H ample P ⟨_, (genericPoint P.subscheme).2⟩
  have empty : R = ⊤ := by
    by_contra nr
    have has : (R.support : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun e =>
      nr ((Scheme.IdealSheafData.support_eq_bot_iff R).mp (SetLike.coe_injective e))
    have pr : 0 < v (Stacks.Divisors.picardClass R) :=
      (ev _).symm ▸ positive_factor s dim H ample R has
    exact noPositiveClassSplit h gen v csum pp pr
  have same : D = P := split.trans (by rw [empty, ← Scheme.IdealSheafData.one_eq_top, mul_one])
  exact (congrArg (fun I : X.IdealSheafData => IsIntegral I.subscheme) same).mpr intP

end FanoThreefolds.PanelE.GenusTenRecognition.Slice
