import DelPezzo.CanonicalNegativeCohomology
import DelPezzo.Cohomology
import MMP.AlgebraicGeometry.Divisor.SectionZeroDivisor
import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
import MMP.AlgebraicGeometry.Resolution.BlowupChartClosedImmersion
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeriesMorphism

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open scoped Stacks.SmallDerivedModel

universe u

namespace DelPezzo

/-- On a smooth surface the sheaf of the negative of a Cartier divisor is the dual
of its divisorial sheaf, by actual multiplication and the structure-sheaf unit. -/
theorem negDivisor_iso_dual {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (D : Divisor X) (hc : D.IsCartier) :
    Nonempty ((-D).divisorialSheaf ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
      D.divisorialSheaf) := by
  letI := hc.isInvertibleModule_divisorialSheaf
  exact ⟨Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf X.ringCatSheaf.2
    D.divisorialSheaf (-D).divisorialSheaf (hc.divisorialSheafTensorIso hc.neg ≪≫
      eqToIso (congrArg Divisor.divisorialSheaf (add_neg_cancel D)) ≪≫
      Divisor.divisorialSheafZeroIso)⟩

/-- A sheaf short exact sequence with vanishing first cohomology at the left induces
a surjection and the exact kernel on actual global sections. -/
theorem exact_global_sections_of_subsingleton_h1 {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hv : Subsingleton (cohomologyOverField k sX S.X₁ 1)) :
    Function.Surjective (S.g.app ⊤) ∧ Function.Exact (S.f.app ⊤) (S.g.app ⊤) := by
  letI := hv
  obtain ⟨δ, _, hfg, hgδ, _⟩ := exists_cohomologyOverField_longExactSequence k sX hS
  let e (M : X.Modules) := cohomologyOverFieldZeroEquivSections k sX M
  have ez (M : X.Modules) : e M 0 = 0 := cohomologyOverFieldZeroEquivSections_zero k sX M
  have nat {M N : X.Modules} (f : M ⟶ N) (x : cohomologyOverField k sX M 0) :
      e N (cohomologyOverFieldMap k sX f 0 x) = f.app ⊤ (e M x) :=
    cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap k sX f x
  constructor
  · intro z
    obtain ⟨a, ha⟩ := (hgδ 0 ((e S.X₃).symm z)).mp (Subsingleton.elim _ _)
    exact ⟨e S.X₂ a, (nat S.g a).symm.trans ((congrArg (e S.X₃) ha).trans
      ((e S.X₃).apply_symm_apply z))⟩
  · intro y
    obtain ⟨b, rfl⟩ := (e S.X₂).surjective y
    constructor
    · intro hb
      obtain ⟨c, hc⟩ := (hfg 0 b).mp ((e S.X₃).injective ((nat S.g b).trans (hb.trans (ez _).symm)))
      exact ⟨e S.X₁ c, (nat S.f c).symm.trans (congrArg (e S.X₂) hc)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := (e S.X₁).surjective z
      have hc := (e S.X₂).injective ((nat S.f c).trans hz)
      exact (nat S.g b).symm.trans ((congrArg (e S.X₃) ((hfg 0 b).mpr ⟨c, hc⟩)).trans (ez _))

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- For an ample anticanonical representative H and every natural n, actual
H¹(X,O(nH)) vanishes. Apply negative-ample Akizuki–Nakano to (n+1)H and dualize. -/
theorem h1_anticanonical_multiple (H : Divisor A.X) (hH : A.IsCanonical (-H))
    (hcH : H.IsCartier) (ha : H.IsAmple hcH) (n : ℕ) :
    Subsingleton (cohomologyOverField k A.s (n • H : Divisor A.X).divisorialSheaf 1) := by
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  let hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let D := n • H
  let N := (n + 1) • H
  let cD : D.IsCartier := hcH.nsmul n
  let cN : N.IsCartier := hcH.nsmul (n + 1)
  letI := hcH.isInvertibleModule_divisorialSheaf
  letI := cN.isInvertibleModule_divisorialSheaf
  letI := cD.neg.isInvertibleModule_divisorialSheaf
  obtain ⟨epow⟩ := MMP.LcBpf.nonempty_tensorPowModule_iso_divisorialSheaf H hcH (n + 1)
  have hpow := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H.divisorialSheaf
    (n + 1) (by omega) ha
  have hN : Stacks.Ample.IsAmple A.X N.divisorialSheaf :=
    (stacks_isAmple_iff_of_iso epow).1 hpow
  obtain ⟨eN⟩ := negDivisor_iso_dual N cN
  have hneg := (derived_cohomology_subsingleton_iff_of_iso A.s eN 1).2
    (negative_ample_derived_vanishing A.s hsm 2 A.surface.2.2 N.divisorialSheaf hN 1 (by decide))
  obtain ⟨ecan⟩ := canonicalDivisor_global_iso A.s hsm (K := -H) hH
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u} A.X.toRingedSpace.sheaf
  let eω : (T.obj (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials A.s) 2)).obj
      (-D).divisorialSheaf ≅ (-N).divisorialSheaf :=
    (T.mapIso ecan.symm).app _ ≪≫ hcH.neg.divisorialSheafTensorIso cD.neg ≪≫
      eqToIso (congrArg Divisor.divisorialSheaf (show -H + -D = -N by
        dsimp [D, N]; rw [succ_nsmul]; abel))
  have hω := (derived_cohomology_subsingleton_iff_of_iso A.s eω 1).2 hneg
  have hdual := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor A.s hsm 2
    A.surface.2.2 (-D).divisorialSheaf 1).2 hω
  obtain ⟨eD⟩ := negDivisor_iso_dual (-D) cD.neg
  have eD' : D.divisorialSheaf ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
      (-D).divisorialSheaf := eqToIso (congrArg Divisor.divisorialSheaf (neg_neg D).symm) ≪≫ eD
  exact (cohomology_subsingleton_iff_derived A.s D.divisorialSheaf 1).2
    ((derived_cohomology_subsingleton_iff_of_iso A.s eD' 1).2 hdual)

/-- For a prime R in the anticanonical linear system, the actual restriction in
every positive degree is onto. Its kernel is exactly the sections multiplied by
the canonical section cutting out R. This also applies when R is singular. -/
theorem anticanonicalPrime_section_sequence (K : Divisor A.X) (hK : A.IsCanonical K)
    (hamp : HasAmpleAnticanonicalDivisor A.s) (R : MMP.Mori.PrimeDivisor A.X)
    (hR : Divisor.LinearlyEquivalent (Finsupp.single R 1 : Divisor A.X) (-K)) (n : ℕ) :
    let H : Divisor A.X := Finsupp.single R 1
    let E := (n • H + H).divisorialSheaf
    let s := MMP.Threefold.Mori.oneSection (Finsupp.single_nonneg.mpr zero_le_one : 0 ≤ H)
    Function.Surjective (pullbackGlobalSections R.idealSheaf.subschemeι E) ∧
      Function.Exact (fun x : (n • H : Divisor A.X).divisorialSubmodule ⊤ =>
        MMP.Positivity.Divisor.sectionMul x s) (pullbackGlobalSections R.idealSheaf.subschemeι E) := by
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  let hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm
  let H : Divisor A.X := Finsupp.single R 1
  let D := n • H
  let E := (D + H).divisorialSheaf
  let hpos : 0 ≤ H := Finsupp.single_nonneg.mpr zero_le_one
  let hle : D ≤ D + H := le_add_of_nonneg_right hpos
  let s := MMP.Threefold.Mori.oneSection hpos
  let f := Divisor.divisorialSheafInclusion hle
  let g := (Scheme.Modules.pullbackPushforwardAdjunction R.idealSheaf.subschemeι).unit.app E
  letI := (hc H).isInvertibleModule_divisorialSheaf
  letI := (hc (-K)).isInvertibleModule_divisorialSheaf
  obtain ⟨K₀, hK₀, h₀, ha₀⟩ := hamp
  have haK := (canonical_representative_ample_iff A.s hsm hK₀ hK h₀ (hc (-K))).1 ha₀
  have ha : H.IsAmple (hc H) := (stacks_isAmple_iff_of_iso hR.divisorialSheafIso).2 haK
  have hcneg : (-H).IsCanonicalDivisor A.s 2 :=
    (show K.IsCanonicalDivisor A.s 2 from hK).of_linearlyEquivalent (by simpa only [neg_neg] using hR.neg)
  have hv := A.h1_anticanonical_multiple H hcneg (hc H) ha n
  obtain ⟨hz, hseq⟩ := Divisor.IsCartier.shortExact_divisorialSheafInclusion_restriction A.s
    inferInstance hsm R (hc D)
  have q : Function.Surjective (g.app ⊤) ∧ Function.Exact (f.app ⊤) (g.app ⊤) :=
    exact_global_sections_of_subsingleton_h1 A.s hseq hv
  have hm (x : D.divisorialSubmodule ⊤) : MMP.Positivity.Divisor.sectionMul x s = f.app ⊤ x := by
    apply Subtype.ext
    change x.1 * ((Divisor.structureSheafToDivisorialSheaf hpos).app ⊤ (1 : Γ(A.X, ⊤))).1 = x.1
    rw [Divisor.coe_structureSheafToDivisorialSheaf_app, map_one, mul_one]
  have hg (x : Γ(E, ⊤)) : pullbackGlobalSections R.idealSheaf.subschemeι E x = g.app ⊤ x := by
    change ((Scheme.Modules.pullback R.idealSheaf.subschemeι).obj E).presheaf.map
      (𝟙 (Opposite.op (⊤ : R.idealSheaf.subscheme.Opens))) (g.app ⊤ x) = _
    exact Functor.map_id_apply _ _ _
  change Function.Surjective (pullbackGlobalSections R.idealSheaf.subschemeι E) ∧
    Function.Exact (fun x : D.divisorialSubmodule ⊤ => MMP.Positivity.Divisor.sectionMul x s)
      (pullbackGlobalSections R.idealSheaf.subschemeι E)
  rw [funext hm, funext hg]
  exact q

end CastelnuovoSurface
end DelPezzo
