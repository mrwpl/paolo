import FanoThreefolds.PanelEBoundaryTarget
import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.GenerationMembers
import FanoThreefolds.PanelEGenus
import FanoThreefolds.DegreeOneSectionRingCohomology
import FanoThreefolds.QuadricsRegularCurve
import FanoThreefolds.RecognitionPairKernel
import FanoThreefolds.RecognitionGeneration

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor)

universe u v

namespace FanoThreefolds.PanelE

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
    (h : P) (gen : Function.Bijective (zmultiplesHom P h)) (v : P →+ ℤ) {b c : P}
    (sum : b + c = h) (left : 0 < v b) (right : 0 < v c) : False := by
  obtain ⟨i,hi⟩ := gen.2 b
  obtain ⟨j,hj⟩ := gen.2 c
  change i • h = b at hi
  change j • h = c at hj
  have pos : 0 < v h := by rw [← sum, map_add]; omega
  have factor (n : ℤ) : v (n • h) = n * v h := by rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  have ip : 0 < i := pos_of_mul_pos_left (by rw [← factor,hi]; exact left) pos.le
  have jp : 0 < j := pos_of_mul_pos_left (by rw [← factor,hj]; exact right) pos.le
  have tot : i + j = (1 : ℤ) := gen.1 (by change (i+j) • h = (1:ℤ) • h; rw [add_zsmul,hi,hj,sum,one_zsmul])
  omega

/-- Every nonzero member of an ample integral Picard generator on a smooth
projective threefold is integral, with its actual Cartier scheme structure. -/
theorem primitiveAmpleMember_isIntegral {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
    (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    IsIntegral (zeroScheme X H (t.eval (op ⊤))).subscheme := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let D := zeroScheme X H (t.eval (op ⊤))
  let h := X.picardClass H invH
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  letI eff : IsEffectiveCartierDivisor D := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  have cl : Stacks.Divisors.picardClass D = h :=
    (X.picardClass_eq_iff _ _ _ _).2 ⟨(invertibleSheafIsoZeroSchemeOfIsRegularSection H t reg).symm⟩
  have hne : D ≠ 1 := by
    intro eq
    have c0 : h = 0 := cl.symm.trans ((Stacks.Divisors.picardClass_congr
      (eq.trans Scheme.IdealSheafData.one_eq_top)).trans Stacks.Divisors.picardClass_top)
    have one : (1:ℤ) = 0 := gen.1 (by change (1:ℤ) • h = (0:ℤ) • h; rw [c0,smul_zero,smul_zero])
    omega
  obtain ⟨P,R,intP,effP,effR,split⟩ := peelIntegralCartier s D eff hne
  letI : IsIntegral P.subscheme := intP
  letI : IsEffectiveCartierDivisor P := effP
  letI : IsEffectiveCartierDivisor R := effR
  let pair := picardIntersection k s (𝟙 X) 3 dim.le
  let v := (pair.toLinearMap (fun _ => h) 0).toAddMonoidHom
  have ev (x : X.picardGroup) : v x = pair ![x,h,h] := by
    change pair (Function.update (fun _ => h) 0 x) = _
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have csum : Stacks.Divisors.picardClass P + Stacks.Divisors.picardClass R = h :=
    (Stacks.Divisors.picardClass_mul P R).symm.trans ((Stacks.Divisors.picardClass_congr split.symm).trans cl)
  have pp : 0 < v (Stacks.Divisors.picardClass P) := by
    rw [ev]
    exact fixedDivisor_ampleSquare_positive s dim H ample P ⟨_, (genericPoint P.subscheme).2⟩
  have empty : R = ⊤ := by
    by_contra nr
    have has : (R.support : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun e =>
      nr ((Scheme.IdealSheafData.support_eq_bot_iff R).mp (SetLike.coe_injective e))
    have pr : 0 < v (Stacks.Divisors.picardClass R) :=
      (ev _).symm ▸ fixedDivisor_ampleSquare_positive s dim H ample R has
    exact noPositiveClassSplit h gen v csum pp pr
  have same : D = P := split.trans (by rw [empty, ← Scheme.IdealSheafData.one_eq_top, mul_one])
  exact (congrArg (fun I : X.IdealSheafData => IsIntegral I.subscheme) same).mpr intP

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso)
open Stacks.ProjectiveFromSections (GeneratesStalks)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)
  (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
  (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)

include dim anti ample in
/-- The first and second intermediate cohomology of every integral anticanonical power vanish. -/
theorem anticanonicalIntermediateCohomology (n : ℤ) (q : ℕ) (pos : 0 < q) (lt : q < 3) :
    Subsingleton (cohomologyOverField k s (tensorPowModule X H n) q) := by
  by_cases hn : 0 ≤ n
  · simpa only [Int.toNat_of_nonneg hn] using
      anticanonicalPowerHigherVanishing s dim H anti ample n.toNat q pos
  · let m := (-n).toNat
    have positive : 0 < m := by dsimp [m]; omega
    have eq : -(m : ℤ) = n := by dsimp [m]; omega
    let e := eqToIso (congrArg (tensorPowModule X H) eq.symm) ≪≫ (recognitionInversePowerIsoDual H m).some
    exact recognitionNegativeCohomology s dim _ (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple
      H m positive ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample)) e q (by omega)

include dim anti ample in
/-- The two successive restrictions to an actual regular anticanonical intersection are
surjective for every integral twist, regardless of singularities of the cuts. -/
theorem anticanonicalPairPowerRestrictions (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection _ _ z →
      let j := (zeroScheme D.subscheme G (z.eval (op ⊤))).subschemeι
      ∀ n : ℤ, Function.Surjective (pullbackGlobalSections i (tensorPowModule X H n)) ∧
        Function.Surjective (pullbackGlobalSections j (tensorPowModule D.subscheme G n)) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  let p := i ≫ s
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  intro z hz j n
  have vanish := anticanonicalIntermediateCohomology s dim H anti ample
  exact ⟨DegreeOneResume.regularPowerRestrictionSurjective s H t reg n
      (vanish (n-1) 1 (by decide) (by decide)),
    DegreeOneResume.regularPowerRestrictionSurjective p G z hz n
      (DegreeOneResume.regularPowerCutCohomologyZero s H t reg (n-1) 1
        (vanish (n-1) 1 (by decide) (by decide)) (vanish (n-1-1) 2 (by decide) (by decide)))⟩

include dim anti ample in
/-- For a nonzero anticanonical member, its defining section spans the exact kernel
of restriction and every section of the restricted polarization lifts. -/
theorem anticanonicalMemberKernel (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let i := (zeroScheme X H (t.eval (op ⊤))).subschemeι
    Function.Surjective (pullbackGlobalSections i H) ∧
      LinearMap.ker (recognitionRestriction s H i) =
        Submodule.span k {show globalSectionsOverField k s H from t.eval (op ⊤)} := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : H.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s H
  letI := recognitionSectionsFinite s H
  intro i
  let f := recognitionRestriction s H i
  let v : globalSectionsOverField k s H := t.eval (op ⊤)
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  have vanO := (cohomologyOverFieldIso k s (tensorPowModuleZeroIso X H) 1).toLinearEquiv.toEquiv.subsingleton_congr.mp
    (anticanonicalIntermediateCohomology s dim H anti ample 0 1 (by decide) (by decide))
  obtain ⟨onto,rank⟩ := restriction_to_regular_member s H t reg (recognitionConstantRank s) vanO
  have onto' : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x,(pullbackGlobalSections_eq_pullbackSectionTop i H x).symm.trans hx⟩
  have zero : f v = 0 := by
    exact (pullbackGlobalSections_eq_pullbackSectionTop i H (t.eval (op ⊤))).symm.trans
      (pullbackGlobalSections_subschemeι_zeroScheme_eq_zero X H (t.eval (op ⊤)))
  have dims := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto',finrank_top] at dims
  have kernel : Module.finrank k (LinearMap.ker f) = 1 := by
    change Module.finrank k (globalSectionsOverField k (i ≫ s) ((Scheme.Modules.pullback i).obj H)) + 1 =
      Module.finrank k (globalSectionsOverField k s H) at rank
    omega
  refine ⟨onto, (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v _).2 zero) ?_).symm⟩
  exact (finrank_span_singleton (show v ≠ 0 from ht)).trans kernel.symm

include dim anti ample in
/-- Any two linearly independent anticanonical sections cut in an actual regular
sequence when the anticanonical polarization generates the integral Picard group. -/
theorem primitiveAnticanonical_regularSecond
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H invH)))
    (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) (b : globalSectionsOverField k s H)
    (hb : b ∉ Submodule.span k {show globalSectionsOverField k s H from t.eval (op ⊤)}) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    IsRegularSection _ _
      (Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)) := by
  intro D G
  letI : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim H ample gen t ht
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have nonzero : pullbackGlobalSections D.subschemeι H b ≠ 0 := by
    intro zero
    apply hb
    rw [← (anticanonicalMemberKernel s dim H anti ample t ht).2]
    exact (pullbackGlobalSections_eq_pullbackSectionTop D.subschemeι H b).symm.trans zero
  exact isRegularSection_of_eval_top_ne_zero G _
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top G _).trans_ne nonzero)

include dim anti ample in
/-- Generation on one actual regular anticanonical intersection lifts to the original
threefold. Every curve section lifts, including if the intersection is nonreduced. -/
theorem anticanonicalGeneration_of_sectionCurve (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj H
    letI := isInvertible_pullbackObj i H
    ∀ z : G.sections, IsRegularSection _ _ z →
      let j := (zeroScheme D.subscheme G (z.eval (op ⊤))).subschemeι
      let L := (Scheme.Modules.pullback j).obj G
      GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) → GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  intro D i G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i H
  intro z hz j L generates
  obtain ⟨first,second⟩ := anticanonicalPairPowerRestrictions s dim H anti ample t reg z hz 1
  exact recognitionGenerates_of_member H _ (DegreeOneResume.restrictionSurjectiveOfIso i (Stacks.Ample.tensorPowModuleOneIso X H) first)
    (recognitionGenerates_of_member G _ (DegreeOneResume.restrictionSurjectiveOfIso j (Stacks.Ample.tensorPowModuleOneIso D.subscheme G) second) generates)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.Ample (tensorPowModule tensorPowModuleZeroIso)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

private theorem independentTopSections {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) (rank : 2 ≤ Module.finrank k (globalSectionsOverField k s A)) :
    ∃ (t : A.sections) (b : globalSectionsOverField k s A), t.eval (op ⊤) ≠ 0 ∧
      b ∉ Submodule.span k {show globalSectionsOverField k s A from t.eval (op ⊤)} := by
  classical
  let V := globalSectionsOverField k s A
  change 2 ≤ Module.finrank k V at rank
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let W := Submodule.span k {v}
  have one : Module.finrank k W = 1 := finrank_span_singleton hv
  have proper : W ≠ ⊤ := by
    intro h
    rw [h,finrank_top] at one
    omega
  obtain ⟨b,hb⟩ := SetLike.exists_notMem_of_ne_top W proper rfl
  let t := Stacks.SheafOfModules.sectionsOfTop A (v : Γ(A, ⊤))
  have value : (show V from t.eval (op ⊤)) = v := Stacks.SheafOfModules.sectionsOfTop_eval_top A _
  refine ⟨t,b,value.trans_ne hv,?_⟩
  exact (congrArg (fun x : V => b ∉ Submodule.span k {x}) value).mpr hb

private theorem nonemptyRegularCutDimension {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [IsProper p] [IsIntegral Y]
    (G : Y.Modules) [Stacks.Ample.IsInvertibleModule Y G] (z : G.sections)
    (reg : IsRegularSection _ _ z) (nz : z.eval (op ⊤) ≠ 0)
    (rank : 2 ≤ Module.finrank k (globalSectionsOverField k p G))
    (d : ℕ) (dimension : topologicalKrullDim Y = ((d+1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (zeroScheme Y G (z.eval (op ⊤))).subscheme = (d : WithBot ℕ∞) := by
  let C := zeroScheme Y G (z.eval (op ⊤))
  letI : LocallyOfFiniteType p := (inferInstance : IsProper p).toLocallyOfFiniteType
  obtain ⟨x,hx⟩ := fixedRestrictedZero_nonempty_of_rank p G rank (z.eval (op ⊤)) nz
  letI : Nonempty C.subscheme := ⟨⟨x,hx⟩⟩
  exact topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k p C
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Y G z).2 reg) dimension

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem unitFirstCohomology_of_powerZero {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (van : Subsingleton (cohomologyOverField k p (tensorPowModule Y L (0 : ℤ)) 1)) :
    Subsingleton (cohomologyOverField k p (SheafOfModules.unit Y.ringCatSheaf) 1) :=
  (cohomologyOverFieldIso k p (tensorPowModuleZeroIso Y L) 1).toLinearEquiv.toEquiv.subsingleton_congr.mp van

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 900000 in
private theorem regularCutFirstStructureCohomology {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (t : A.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t)
    (van₀ : Subsingleton (cohomologyOverField k s (tensorPowModule X A (0 : ℤ)) 1))
    (vanPrev : Subsingleton (cohomologyOverField k s (tensorPowModule X A ((0 : ℤ) - 1)) (1 + 1))) :
    let D := zeroScheme X A (t.eval (op ⊤))
    Subsingleton (cohomologyOverField k (D.subschemeι ≫ s) (SheafOfModules.unit D.subscheme.ringCatSheaf) 1) := by
  intro D
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  have cut : Subsingleton (cohomologyOverField k (i ≫ s) (tensorPowModule D.subscheme G (0 : ℤ)) 1) :=
    DegreeOneResume.regularPowerCutCohomologyZero s A t reg (0 : ℤ) (1 : ℕ) van₀ vanPrev
  exact unitFirstCohomology_of_powerZero (i ≫ s) G cut

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 900000 in
private theorem firstAnticanonicalRestriction {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (t : A.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X A (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj A
    let p := i ≫ s
    Function.Surjective (pullbackGlobalSections i A) ∧
      Module.finrank k (globalSectionsOverField k p G) + 1 = Module.finrank k (globalSectionsOverField k s A) ∧
      Subsingleton (cohomologyOverField k p (SheafOfModules.unit D.subscheme.ringCatSheaf) 1) := by
  intro D i G p
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have van₀ : Subsingleton (cohomologyOverField k s (tensorPowModule X A (0 : ℤ)) 1) :=
    anticanonicalIntermediateCohomology s dim A anti ample (0 : ℤ) 1 (by decide) (by decide)
  have vanPrev : Subsingleton (cohomologyOverField k s (tensorPowModule X A ((0 : ℤ) - 1)) (1 + 1)) :=
    anticanonicalIntermediateCohomology s dim A anti ample ((0 : ℤ) - 1) (1 + 1) (by decide) (by decide)
  obtain ⟨onto,rank⟩ := restriction_to_regular_member s A t reg (recognitionConstantRank s)
    (unitFirstCohomology_of_powerZero s A van₀)
  exact ⟨onto,rank,regularCutFirstStructureCohomology s A t reg van₀ vanPrev⟩

set_option maxHeartbeats 700000 in
private theorem anticanonicalSecondSectionData {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X A)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass A inv)))
    (four : 4 ≤ Module.finrank k (globalSectionsOverField k s A))
    (t : A.sections) (b : globalSectionsOverField k s A) (ht : t.eval (op ⊤) ≠ 0)
    (hb : b ∉ Submodule.span k {show globalSectionsOverField k s A from t.eval (op ⊤)}) :
    let D := zeroScheme X A (t.eval (op ⊤))
    let i := D.subschemeι
    let G := (Scheme.Modules.pullback i).obj A
    letI := isInvertible_pullbackObj i A
    let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
    let C := zeroScheme D.subscheme G (z.eval (op ⊤))
    let j := C.subschemeι
    let L := (Scheme.Modules.pullback j).obj G
    IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 ∧ IsRegularSection _ _ z ∧
      topologicalKrullDim C.subscheme = 1 ∧ Function.Surjective (pullbackSectionTop (j ≫ i) A) ∧
      Module.finrank k (globalSectionsOverField k (j ≫ i ≫ s) L) + 2 = Module.finrank k (globalSectionsOverField k s A) := by
  let D := zeroScheme X A (t.eval (op ⊤))
  let i := D.subschemeι
  let G := (Scheme.Modules.pullback i).obj A
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj i A
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let j := C.subschemeι
  let L := (Scheme.Modules.pullback j).obj G
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI intD : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral s dim A ample gen t ht
  let p := i ≫ s
  letI : IsProper p := inferInstanceAs (IsProper (D.subschemeι ≫ s))
  have reg := isRegularSection_of_eval_top_ne_zero A t ht
  have dD : topologicalKrullDim D.subscheme = 2 := nonemptyRegularCutDimension s A t reg ht (by omega) 2 dim
  obtain ⟨liftD,rankD,h1⟩ := firstAnticanonicalRestriction s dim A anti ample t reg
  change Module.finrank k (globalSectionsOverField k p G) + 1 = Module.finrank k (globalSectionsOverField k s A) at rankD
  have rz : IsRegularSection _ _ z := primitiveAnticanonical_regularSecond s dim A anti ample gen t ht b hb
  have nonzero : pullbackGlobalSections i A b ≠ 0 := by
    intro zero
    apply hb
    rw [← (anticanonicalMemberKernel s dim A anti ample t ht).2]
    exact (pullbackGlobalSections_eq_pullbackSectionTop i A b).symm.trans zero
  have nz : z.eval (op ⊤) ≠ 0 := (Stacks.SheafOfModules.sectionsOfTop_eval_top G _).trans_ne nonzero
  have dC : topologicalKrullDim C.subscheme = 1 := nonemptyRegularCutDimension p G z rz nz (by omega) 1 dD
  obtain ⟨liftC,rankC⟩ := restriction_to_regular_member p G z rz (recognitionConstantRank p) h1
  have onto := recognitionCompositeRestrictionSurjective i j A (liftC.comp liftD)
  change Module.finrank k (globalSectionsOverField k (j ≫ p) L) + 1 =
    Module.finrank k (globalSectionsOverField k p G) at rankC
  exact ⟨intD,dD,rz,dC,onto,(congrArg Nat.succ rankC).trans rankD⟩

set_option maxHeartbeats 500000 in
/-- Under the numerical rank-one, exact-index-one Fano hypotheses, two independent
anticanonical sections cut a one-dimensional complete intersection on an integral
surface. Every section of its restricted polarization lifts to the threefold. -/
theorem exists_anticanonicalRegularPair {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    ∃ (t : A.sections) (b : globalSectionsOverField k s A),
      t.eval (op ⊤) ≠ 0 ∧
      b ∉ Submodule.span k {show globalSectionsOverField k s A from t.eval (op ⊤)} ∧
      IsRegularSection _ _ t ∧
      let D := zeroScheme X A (t.eval (op ⊤))
      let i := D.subschemeι
      let G := (Scheme.Modules.pullback i).obj A
      letI := isInvertible_pullbackObj i A
      let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections i A b)
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let j := C.subschemeι
      let L := (Scheme.Modules.pullback j).obj G
      IsIntegral D.subscheme ∧ topologicalKrullDim D.subscheme = 2 ∧ IsRegularSection _ _ z ∧
      topologicalKrullDim C.subscheme = 1 ∧ Function.Surjective (pullbackSectionTop (j ≫ i) A) ∧
      Module.finrank k (globalSectionsOverField k (j ≫ i ≫ s) L) + 2 =
        Module.finrank k (globalSectionsOverField k s A) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index => ?_
  obtain ⟨gen,finite,_,g,gpos,_,rank⟩ := genusNumericsStatement_proved k X s dim ample rho index
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have four : 4 ≤ Module.finrank k (globalSectionsOverField k s A) := by
    change (Module.finrank k (globalSectionsOverField k s A) : ℤ) = g + 2 at rank
    omega
  obtain ⟨t,b,ht,hb⟩ := independentTopSections s A (by omega)
  exact ⟨t,b,ht,hb,isRegularSection_of_eval_top_ne_zero A t ht,
    anticanonicalSecondSectionData s dim A (Iso.refl A) ample gen four t b ht hb⟩

end FanoThreefolds.PanelE

end

universe u
namespace FanoThreefolds.PanelE

/-- The regular-pair conclusion uses only the conventional index-one hypotheses. -/
theorem anticanonicalRegularPairStatement_proved : AnticanonicalRegularPairStatement.{u} :=
  fun _ _ _ _ _ s _ _ hd => exists_anticanonicalRegularPair s hd

end FanoThreefolds.PanelE
