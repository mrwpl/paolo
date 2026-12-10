import DelPezzo.ContractionPairing

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

section Canonical

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
variable [MMP.Mori.IsVariety k sX] [IsProper sX]
variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

theorem canonicalBundle_invertible (hsm : IsSmoothScheme sX)
    (hd : topologicalKrullDim X = 2) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (canonicalBundle sX) := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor_of_isSmoothScheme sX hsm hd
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K).isInvertibleModule_divisorialSheaf
  obtain ⟨e⟩ := canonicalDivisor_global_iso sX hsm hK
  exact invertible_of_iso e

/-- The approved square predicate has a value on every smooth proper surface. -/
theorem canonicalSquareIs_exists (hsm : IsSmoothScheme sX) (hd : topologicalKrullDim X = 2) :
    ∃ n : ℤ, CanonicalSquareIs sX n := by
  letI := canonicalBundle_invertible sX hsm hd
  exact ⟨_, (canonicalSquareIs_iff sX hd.le _).2 rfl⟩

theorem canonicalSquareIs_unique {n m : ℤ}
    (hn : CanonicalSquareIs sX n) (hm : CanonicalSquareIs sX m) : n = m := by
  obtain ⟨_, hd, hω, hn⟩ := hn
  letI := hω
  have hn' : CanonicalSquareIs sX n := ⟨inferInstance, hd, hω, hn⟩
  exact ((canonicalSquareIs_iff sX hd n).1 hn').symm.trans
    ((canonicalSquareIs_iff sX hd m).1 hm)

/-- The square of the actual canonical sheaf agrees with the square of any
canonical Cartier representative. -/
theorem canonicalSquareIs_iff_divisor (hsm : IsSmoothScheme sX)
    (hd : topologicalKrullDim X = 2) {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX 2) (hcart : K.IsCartier) (n : ℤ) :
    letI := hcart.isInvertibleModule_divisorialSheaf
    CanonicalSquareIs sX n ↔ surfacePair sX hd.le K.divisorialSheaf K.divisorialSheaf = n := by
  letI := hcart.isInvertibleModule_divisorialSheaf
  letI := canonicalBundle_invertible sX hsm hd
  obtain ⟨e⟩ := canonicalDivisor_global_iso sX hsm hK
  rw [canonicalSquareIs_iff sX hd.le,
    ← surfacePair_congr_left sX hd.le (canonicalBundle sX) e,
    ← surfacePair_congr_right sX hd.le K.divisorialSheaf e]

/-- Positive canonical square follows from anticanonical ampleness; it is
not an extra hypothesis in contraction. -/
theorem canonicalSquareIs_pos_of_anticanonical (hsm : IsSmoothScheme sX)
    (hd : topologicalKrullDim X = 2) (hamp : HasAmpleAnticanonicalDivisor sX)
    {n : ℤ} (hn : CanonicalSquareIs sX n) : 0 < n := by
  obtain ⟨K, hK, hneg, ha⟩ := hamp
  have hc : K.IsCartier := by simpa using hneg.neg
  letI := hc.isInvertibleModule_divisorialSheaf
  letI := hneg.isInvertibleModule_divisorialSheaf
  have ha' : Scheme.Modules.IsAmple X (-K).divisorialSheaf :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2 ha
  letI := invertible_pair (-K).divisorialSheaf (-K).divisorialSheaf
  have hpos := AlgebraicGeometry.intersectionNumber_pos k sX (𝟙 X) 2 hd
    ![(-K).divisorialSheaf, (-K).divisorialSheaf] (fun j => by fin_cases j <;> exact ha')
  change 0 < surfacePair sX hd.le (-K).divisorialSheaf (-K).divisorialSheaf at hpos
  rw [surfacePair_divisor_neg_square sX hd.le hc,
    (canonicalSquareIs_iff_divisor sX hsm hd hK hc n).1 hn] at hpos
  exact hpos

end Canonical

/-- The field degree of a birational morphism, in the native intersection
formula's convention, is one. -/
theorem degreeOver_eq_one_of_birational {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : MMP.Mori.IsBirationalMorphism f)
    [IsDominant f] [LocallyOfFiniteType f] : AlgebraicGeometry.degreeOver f = 1 := by
  letI := (AlgebraicGeometry.functionFieldMap f).toAlgebra
  have heq : AlgebraicGeometry.functionFieldMap f = dominantFunctionFieldMap f :=
    (congrArg CommRingCat.Hom.hom
      (stalkMap_cast_target f (genericPoint X) (map_genericPoint_of_isDominant f))).symm
  rw [AlgebraicGeometry.degreeOver_eq_finrank f heq]
  let e := AlgEquiv.ofBijective (Algebra.ofId Y.functionField X.functionField)
    hf.functionFieldMap_bijective
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

end DelPezzo
