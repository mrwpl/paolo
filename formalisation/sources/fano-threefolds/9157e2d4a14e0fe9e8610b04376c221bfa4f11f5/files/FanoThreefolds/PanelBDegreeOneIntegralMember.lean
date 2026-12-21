import FanoThreefolds.PanelBDegreeOneMemberProposal
import FanoThreefolds.QuadricsRegularCurve

/-! Integrality of the full zero scheme of a nonzero degree-one polarization section. -/

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open scoped BigOperators
universe u

namespace FanoThreefolds.DegreeOneResume

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance memberMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules)
  [Stacks.Ample.IsInvertibleModule X H] (ample : Scheme.Modules.IsAmple X H)
  (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 1)

include hd ample square cube in
/-- Actual degree of every nonzero Cartier member, on its full scheme structure. -/
theorem degreeOneMemberDegree (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    ∃ d : topologicalKrullDim D.subscheme = 2,
      selfIntersectionNumber k s D.subschemeι 2 d.le H = 1 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  let D := zeroScheme X H (t.eval (op ⊤))
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg
  letI : ConnectedSpace D.subscheme := generationMemberConnected s hd H ample square t reg
  letI : Nonempty D.subscheme := ConnectedSpace.toNonempty
  have dimD : topologicalKrullDim D.subscheme = 2 :=
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k s D inferInstance (d := 2) hd
  refine ⟨dimD, ?_⟩
  have eqn := intersectionNumber_eq_of_isEffectiveCartierDivisor k s (𝟙 X) 2 hd.le
    (fun _ => H) D dimD.le (((Scheme.Modules.pullbackId X).app H) ≪≫
      invertibleSheafIsoZeroSchemeOfIsRegularSection H t reg)
  change intersectionNumber k s (𝟙 X) 3 hd.le (fun _ => H) = 1 at cube
  change intersectionNumber k s D.subschemeι 2 dimD.le (fun _ => H) = 1
  simpa only [Category.comp_id] using eqn.symm.trans cube

include hd ample square cube in
/-- Positive component degrees and generic lengths sum to exactly one. -/
theorem degreeOneMemberComponentDegrees (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let F := memberStructureModule D
    ∃ d : topologicalKrullDim D.subscheme = 2,
      let degree := fun W : TopDimIntegralSubscheme F =>
        selfIntersectionNumber k s W.1.subschemeι 2
          (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme D.subschemeι d W) H
      (∀ W, 0 < Stacks.Chow.sheafMultiplicity F W.genericPt ∧ 0 < degree W) ∧
      (∑ᶠ W, Stacks.Chow.sheafMultiplicity F W.genericPt * degree W) = 1 := by
  let D := zeroScheme X H (t.eval (op ⊤))
  let F := memberStructureModule D
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨d,total⟩ := degreeOneMemberDegree s hd H ample square cube t ht
  letI : (Stacks.Ample.unitModule D.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (D.subschemeι ≫ s)
  letI : F.IsCoherent := isCoherent_pushforward_of_isClosedImmersion D.subschemeι _
  have supportDim : topologicalKrullDim (_root_.SheafOfModules.supp F) = 2 := by
    change topologicalKrullDim (_root_.SheafOfModules.supp
      ((Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme))) = 2
    rw [Stacks.Chow.supp_pushforwardStructureSheaf,topologicalKrullDim_range_eq D.subschemeι,d]
  refine ⟨d,fun W => ⟨sheafMultiplicity_genericPt_pos k s F W,?_⟩,?_⟩
  · exact selfIntersectionNumber_pos k s W.1.subschemeι 2 (W.2.2.2.trans supportDim) H ample
  · exact (intersectionNumber_eq_sum_topDimComponents k s D.subschemeι 2 d (fun _ => H)).symm.trans total

include hd ample square cube in
theorem degreeOneMemberComponentCount (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    let D := zeroScheme X H (t.eval (op ⊤))
    Nat.card (TopDimIntegralSubscheme (memberStructureModule D)) ≤ 1 := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  let D := zeroScheme X H (t.eval (op ⊤))
  let F := memberStructureModule D
  letI : (Stacks.Ample.unitModule D.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (D.subschemeι ≫ s)
  letI : F.IsCoherent := isCoherent_pushforward_of_isClosedImmersion D.subschemeι _
  letI : Finite (TopDimIntegralSubscheme F) := finite_topDimIntegralSubscheme k s F
  letI := Fintype.ofFinite (TopDimIntegralSubscheme F)
  obtain ⟨d,positive,total⟩ := degreeOneMemberComponentDegrees s hd H ample square cube t ht
  change Nat.card (TopDimIntegralSubscheme F) ≤ 1
  rw [Nat.card_eq_fintype_card]
  rw [finsum_eq_sum_of_fintype] at total
  have le : (Fintype.card (TopDimIntegralSubscheme F) : ℤ) ≤ 1 := by
    calc
      _ = ∑ _W : TopDimIntegralSubscheme F, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun W _ => by
        have h := Int.mul_pos (positive W).1 (positive W).2
        omega)
      _ = 1 := total
  exact_mod_cast le

include hd ample square cube in
/-- Every point of the Cartier member lies on the same actual integral surface. -/
theorem degreeOneMemberIrreducible (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    IrreducibleSpace (zeroScheme X H (t.eval (op ⊤))).subscheme := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  let D := zeroScheme X H (t.eval (op ⊤))
  let F := memberStructureModule D
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg
  letI : ConnectedSpace D.subscheme := generationMemberConnected s hd H ample square t reg
  have memberNonempty : Nonempty D.subscheme := ConnectedSpace.toNonempty
  letI : (Stacks.Ample.unitModule D.subscheme).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (D.subschemeι ≫ s)
  letI : F.IsCoherent := isCoherent_pushforward_of_isClosedImmersion D.subschemeι _
  letI : Finite (TopDimIntegralSubscheme F) := finite_topDimIntegralSubscheme k s F
  letI := Fintype.ofFinite (TopDimIntegralSubscheme F)
  have count := degreeOneMemberComponentCount s hd H ample square cube t ht
  change Nat.card (TopDimIntegralSubscheme F) ≤ 1 at count
  rw [Nat.card_eq_fintype_card] at count
  letI : Subsingleton (TopDimIntegralSubscheme F) := Fintype.card_le_one_iff_subsingleton.mp count
  obtain ⟨dimD,_⟩ := degreeOneMemberDegree s hd H ample square cube t ht
  have dimF : topologicalKrullDim (_root_.SheafOfModules.supp F) = 2 := by
    change topologicalKrullDim (_root_.SheafOfModules.supp
      ((Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme))) = 2
    rw [Stacks.Chow.supp_pushforwardStructureSheaf,topologicalKrullDim_range_eq D.subschemeι,dimD]
  let encode (P : X.IdealSheafData) (integral : IsIntegral P.subscheme)
      (dim : topologicalKrullDim P.subscheme = 2) (subset : (P.support : Set X) ⊆ D.support) :
      TopDimIntegralSubscheme F :=
    ⟨P,integral,by
      change (P.support : Set X) ⊆ _root_.SheafOfModules.supp
        ((Scheme.Modules.pushforward D.subschemeι).obj (Stacks.Ample.unitModule D.subscheme))
      rw [Stacks.Chow.supp_pushforwardStructureSheaf,D.range_subschemeι]
      exact subset,dim.trans dimF.symm⟩
  let z : D.subscheme := Classical.choice memberNonempty
  obtain ⟨P,hP,dP,hzP,subP⟩ := exists_member_surface_through s hd D inferInstance z.1 z.2
  have whole : (D.support : Set X) ⊆ P.support := by
    intro x hx
    obtain ⟨Q,hQ,dQ,hxQ,subQ⟩ := exists_member_surface_through s hd D inferInstance x hx
    have same : Q = P := congrArg Subtype.val
      (Subsingleton.elim (encode Q hQ dQ subQ) (encode P hP dP subP))
    change x ∈ P.support
    exact (congrArg (fun I : X.IdealSheafData => x ∈ I.support) same).mp hxQ
  have supports : (D.support : Set X) = P.support := Set.Subset.antisymm whole subP
  letI : IrreducibleSpace (P.support : Set X) := @irreducibleSpace_of_isIntegral P.subscheme hP
  have irredP : IsIrreducible (P.support : Set X) := IsIrreducible.of_subtype
  have irredD : IsIrreducible (D.support : Set X) :=
    (congrArg (fun S : Set X => IsIrreducible S) supports).mpr irredP
  exact Subtype.irreducibleSpace irredD

/-- A polarization of cube one cannot be a nontrivial power of a Cartier divisor line. -/
theorem degreeOneMember_ne_power {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [IsIntegral X] (d : topologicalKrullDim X ≤ 3)
    (H : X.Modules) [hH : Stacks.Ample.IsInvertibleModule X H]
    (one : selfIntersectionNumber k s (𝟙 X) 3 d H = 1)
    (t : H.sections) (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t)
    (B : X.IdealSheafData) [Stacks.Divisors.IsEffectiveCartierDivisor B]
    (n : ℕ) (hn : 2 ≤ n) : zeroScheme X H (t.eval (op ⊤)) ≠ B ^ n := by
  intro eqn
  let L := Stacks.Divisors.divisorSheaf B
  letI hL : Stacks.Ample.IsInvertibleModule X L := Stacks.Divisors.isInvertible_divisorSheaf B
  let iso : H ≅ Stacks.Divisors.invertibleSheaf' (B ^ n) :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection H t reg ≪≫
      eqToIso (congrArg Stacks.Divisors.invertibleSheaf' eqn)
  have multiple : X.picardClass H hH = (n : ℤ) • X.picardClass L hL :=
    ((X.picardClass_eq_iff H _ hH (Stacks.Divisors.isInvertible_invertibleSheaf_picard (B ^ n))).mpr
      ⟨iso⟩).trans (Stacks.Divisors.picardClass_pow B n)
  have scales := cube_of_picardClass_eq_zsmul s d H L (n : ℤ) multiple
  have divides : (n : ℤ) ^ 3 ∣ 1 := ⟨_,one.symm.trans scales⟩
  have upper := Int.le_of_dvd (by decide : 0 < (1 : ℤ)) divides
  have lower := pow_le_pow_left₀ (by decide : 0 ≤ (2 : ℤ))
    (show (2 : ℤ) ≤ n by exact_mod_cast hn) 3
  omega

include hd ample square cube in
/-- Every nonzero member is integral on its actual scheme structure. -/
theorem degreeOneMemberIntegral (t : H.sections) (ht : t.eval (op ⊤) ≠ 0) :
    IsIntegral (zeroScheme X H (t.eval (op ⊤))).subscheme := by
  let D := zeroScheme X H (t.eval (op ⊤))
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : IrreducibleSpace D.subscheme := degreeOneMemberIrreducible s hd H ample square cube t ht
  have reg := isRegularSection_of_eval_top_ne_zero H t ht
  letI : Stacks.Divisors.IsEffectiveCartierDivisor D :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr reg
  have regularX : IsRegular X := (isRegular_iff_regular_stalks X).2
    ⟨inferInstance,isRegularLocalRing_stalk_of_smooth_over_field s⟩
  obtain ⟨S,prime,cover⟩ := exists_integral_effectiveCartierDivisors_cover_supportSet D inferInstance (.inr regularX)
  let η := genericPoint D.subscheme
  obtain ⟨P,hP,hηP⟩ := cover _ (show D.subschemeι η ∈ D.supportSet from η.2)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor P := (prime P hP).2
  have subset : D.supportSet ⊆ P.supportSet := by
    intro x hx
    let z : D.subscheme := ⟨x,hx⟩
    exact ((genericPoint_specializes z).map D.subschemeι.continuous).mem_closed P.isClosed_supportSet hηP
  obtain ⟨n,hn⟩ := exists_pow_eq_of_supportSet_subset D P inferInstance (prime P hP).1 inferInstance subset
  have le : n ≤ 1 := by
    by_contra! two
    exact degreeOneMember_ne_power s hd.le H cube t reg P n (by omega) hn
  cases n with
  | zero =>
    have empty : D = ⊤ := hn.trans ((pow_zero P).trans Scheme.IdealSheafData.one_eq_top)
    have inside : D.subschemeι η ∈ D.supportSet := η.2
    have emptySupport : D.supportSet = (∅ : Set X) :=
      congrArg (fun I : X.IdealSheafData => I.supportSet) empty
    have impossible := (congrArg (fun S : Set X => D.subschemeι η ∈ S) emptySupport).mp inside
    exact (Set.notMem_empty (D.subschemeι η) impossible).elim
  | succ n =>
    have n0 : n = 0 := by omega
    subst n
    have same : D = P := hn.trans (pow_one P)
    change IsIntegral D.subscheme
    exact (congrArg (fun I : X.IdealSheafData => IsIntegral I.subscheme) same).mpr (prime P hP).1

end FanoThreefolds.DegreeOneResume

namespace FanoThreefolds.PanelB.DegreeOne

/-- Every nonzero section of the original degree-one polarization cuts an integral member. -/
theorem integralMemberStatement_proved : IntegralMemberStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample square cube t ht
  exact FanoThreefolds.DegreeOneResume.degreeOneMemberIntegral s hd H ample square cube t ht

end FanoThreefolds.PanelB.DegreeOne
