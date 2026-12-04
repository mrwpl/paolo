import DelPezzo.ContractionNumerics
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.PicardForm
import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeComponents

open CategoryTheory AlgebraicGeometry

universe u

namespace DelPezzo

/-- Divisibility against all integral test classes detects divisibility of the class itself. -/
def PairDetectsDivisibility {P : Type*} [AddCommGroup P] (b : P → P → ℤ) : Prop :=
  ∀ (t : ℤ) (L : P), (∀ M : P, t ∣ b L M) → ∃ N : P, L = t • N

theorem pairDetectsDivisibility_of_equiv {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    {b : P → P → ℤ} {c : Q → Q → ℤ} (e : P ≃+ Q)
    (h : ∀ x y, c (e x) (e y) = b x y) (hb : PairDetectsDivisibility b) :
    PairDetectsDivisibility c := by
  intro t L ht
  obtain ⟨x, rfl⟩ := e.surjective L
  obtain ⟨N, hN⟩ := hb t x (fun M => (h x M) ▸ ht (e M))
  exact ⟨e N, hN ▸ map_zsmul e t N⟩

/-- The condition is preserved in both directions by an integral orthogonal
exceptional summand of self-intersection −1. -/
theorem pairDetectsDivisibility_exceptional_iff {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    {b : P → P → ℤ} {c : Q → Q → ℤ} (e : P × ℤ ≃+ Q)
    (h : ∀ x y : P × ℤ, c (e x) (e y) = b x.1 y.1 - x.2 * y.2)
    (hzero : ∀ x, b x 0 = 0) : PairDetectsDivisibility c ↔ PairDetectsDivisibility b := by
  constructor
  · intro hc t L ht
    obtain ⟨N, hN⟩ := hc t (e (L, 0)) (fun q => by
      obtain ⟨⟨M, n⟩, rfl⟩ := e.surjective q
      simpa only [h, zero_mul, sub_zero] using ht M)
    obtain ⟨v, rfl⟩ := e.surjective N
    exact ⟨v.1, congrArg Prod.fst (e.injective (hN.trans (map_zsmul e t v).symm))⟩
  · intro hb t L ht
    obtain ⟨⟨x,n⟩, rfl⟩ := e.surjective L
    obtain ⟨N, hN⟩ := hb t x (fun M => by
      simpa only [h, mul_zero, sub_zero] using ht (e (M, 0)))
    have hn : t ∣ n := by simpa [h, hzero] using ht (e (0, -1))
    obtain ⟨z, hZ⟩ := hn
    refine ⟨e (N,z), ?_⟩
    rw [← map_zsmul e]
    apply congrArg e
    exact Prod.ext hN (by simpa only [Prod.smul_snd, smul_eq_mul] using hZ)

section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
variable (hd : topologicalKrullDim X ≤ 2)

private theorem update_pair_zero {T : Type*} (a b c : T) :
    Function.update ![a,b] (0 : Fin 2) c = ![c,b] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem update_pair_one {T : Type*} (a b c : T) :
    Function.update ![a,b] (1 : Fin 2) c = ![a,c] := by
  funext i
  fin_cases i <;> simp [Function.update]

/-- The two-variable integral intersection form on the actual Picard group. -/
noncomputable def surfacePicardForm : Stacks.Picard.ofScheme X →+ Stacks.Picard.ofScheme X →+ ℤ := by
  let B := picardIntersection k s (𝟙 X) 2 hd
  refine AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => B ![x,y]) (fun y z => ?_))
    (fun x z => ?_)
  · simpa only [update_pair_one] using B.map_update_add ![x,y] 1 y z
  · ext y
    change B ![x + z,y] = B ![x,y] + B ![z,y]
    simpa only [update_pair_zero] using B.map_update_add ![x,y] 0 x z

theorem surfacePicardForm_apply (x y : Stacks.Picard.ofScheme X) :
    surfacePicardForm s hd x y = surfacePair s hd (picardRep x) (picardRep y) := by
  letI := invertible_pair (picardRep x) (picardRep y)
  exact intersectionNumber_congr_family k s (𝟙 X) 2 hd
    (show (fun i : Fin 2 => picardRep (![x,y] i)) = ![picardRep x, picardRep y] from
      funext fun i => by fin_cases i <;> rfl)

theorem surfacePicardForm_picardClass (L M : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    surfacePicardForm s hd (Stacks.SheafOfModules.picardClass _ _ L hL)
      (Stacks.SheafOfModules.picardClass _ _ M hM) = surfacePair s hd L M := by
  obtain ⟨e⟩ := nonempty_picardRep_picardClass_iso L hL
  obtain ⟨f⟩ := nonempty_picardRep_picardClass_iso M hM
  rw [surfacePicardForm_apply, surfacePair_congr_left s hd _ e, surfacePair_congr_right s hd L f]

theorem surfacePicardForm_comm (x y : Stacks.Picard.ofScheme X) :
    surfacePicardForm s hd x y = surfacePicardForm s hd y x := by
  rw [surfacePicardForm_apply, surfacePicardForm_apply, surfacePair_comm]

theorem surfacePicardForm_pullback {Y : Scheme.{u}} (r : Y ⟶ Spec (.of k)) [IsProper r]
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsProper f] [IsDominant f]
    (overField : f ≫ s = r) (hx : topologicalKrullDim X = 2) (hy : topologicalKrullDim Y = 2)
    (hf : AlgebraicGeometry.degreeOver f = 1) (x y : Stacks.Picard.ofScheme X) :
    surfacePicardForm r hy.le (Stacks.Picard.schemePullbackClassHom f x)
      (Stacks.Picard.schemePullbackClassHom f y) = surfacePicardForm s hx.le x y := by
  obtain ⟨e⟩ := Stacks.PicardCurve.nonempty_rep_schemePullbackClass_iso f x
  obtain ⟨g⟩ := Stacks.PicardCurve.nonempty_rep_schemePullbackClass_iso f y
  simp only [surfacePicardForm_apply, Stacks.Picard.schemePullbackClassHom,
    Stacks.Picard.pullbackClassHom_apply]
  exact (surfacePair_congr_left r hy.le _ e).trans
    ((surfacePair_congr_right r hy.le _ g).trans
      (surfacePair_pullback_degree_one r s f overField hy hx hf _ _))

/-- A smooth proper surface has integral saturation when its actual Picard pairing
detects divisibility by every integer. -/
def HasSaturatedPicardIntersection (s : X ⟶ Spec (.of k)) : Prop :=
  ∀ [IsProper s] (hd : topologicalKrullDim X ≤ 2),
    PairDetectsDivisibility (fun x y => surfacePicardForm s hd x y)

end Geometry

end DelPezzo
