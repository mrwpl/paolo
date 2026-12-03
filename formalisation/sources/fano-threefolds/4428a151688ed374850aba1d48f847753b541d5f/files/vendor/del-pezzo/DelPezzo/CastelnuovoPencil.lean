import DelPezzo.CanonicalNegative
import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u

namespace DelPezzo

/-- A two-dimensional space of sections can be chosen through a prescribed nonzero section. -/
theorem exists_independent_with_prescribed_section {k V : Type u} [Field k]
    [AddCommGroup V] [Module k V] (s : V) (hs : s ≠ 0) (h : 2 ≤ Module.finrank k V) :
    ∃ t : V, LinearIndependent k ![t, s] := by
  classical
  have hproper : Submodule.span k {s} ≠ ⊤ := by
    intro he
    have heq := finrank_span_singleton (K := k) hs
    rw [he, finrank_top] at heq
    omega
  obtain ⟨t, ht⟩ := SetLike.exists_notMem_of_ne_top _ hproper
  refine ⟨t, linearIndependent_fin2.2 ⟨hs, ?_⟩⟩
  intro a ha
  exact ht (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)

section Sections

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X] [CompactSpace X]

/-- The zero divisor of the canonical section of an effective divisor equals that divisor,
including with its multiplicities. -/
theorem zeroDivisor_oneSection (D : Divisor X) (hD : 0 ≤ D) :
    ∃ hn : MMP.Threefold.Mori.oneSection hD ≠ 0,
      D.zeroDivisor (MMP.Threefold.Mori.oneSection hD) hn = D := by
  let s := MMP.Threefold.Mori.oneSection hD
  have hs : MMP.Mori.Divisor.sectionToRationalFunctions (M := D) s = 1 := by
    change MMP.Mori.rationalFunctionsPresheafTopEquiv X
      (((MMP.Mori.Divisor.structureSheafToDivisorialSheaf hD).app ⊤ (1 : Γ(X, ⊤))).1) = 1
    rw [MMP.Mori.Divisor.coe_structureSheafToDivisorialSheaf_app, map_one, map_one]
  have hn : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    have h01 : (0 : MMP.Mori.RationalFunctions X) = 1 :=
      (map_zero (MMP.Mori.rationalFunctionsPresheafTopEquiv X)).symm.trans hs
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    let Z : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    exact zero_ne_one (congrFun h01 Z)
  refine ⟨hn, ?_⟩
  have hu : (MMP.Mori.Divisor.isUnit_sectionToRationalFunctions hn).unit = 1 := Units.ext hs
  change MMP.Mori.principalDivisor (MMP.Mori.Divisor.isUnit_sectionToRationalFunctions hn).unit + D = D
  rw [hu, MMP.Mori.principalDivisor_one, zero_add]

/-- If the zeros of a section of O(D) contain D, its rational function is regular everywhere.
This uses the actual valuation condition defining the divisorial sheaf. -/
theorem mem_zeroDivisorialSubmodule_of_le_zeroDivisor (D : Divisor X)
    (s : D.divisorialSubmodule ⊤) (hs : s ≠ 0) (h : D ≤ D.zeroDivisor s hs) :
    s.1 ∈ (0 : Divisor X).divisorialSubmodule ⊤ := by
  let f := (MMP.Mori.Divisor.isUnit_sectionToRationalFunctions hs).unit
  intro P hP
  right
  have hf : (f : MMP.Mori.RationalFunctions X) P.component = s.1 ⟨P.component, trivial⟩ := rfl
  rw [← hf, P.valuation_component, WithZero.exp_le_exp]
  have hv := h P
  change D P ≤ (MMP.Mori.principalDivisor f).coeff P + D P at hv
  rw [MMP.Mori.coeff_principalDivisor] at hv
  change -(0 : ℤ) ≤ P.ord f
  omega

end Sections

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] (A : CastelnuovoSurface k)

/-- A pencil through the prime C with another member avoiding C as a component.
The two sections live in the actual k-space of O(C). -/
theorem exists_primePencil_without_fixed_curve (C : MMP.Mori.PrimeDivisor A.X)
    (h : 2 ≤ Module.finrank k (A.divisorSections (Finsupp.single C 1))) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
    let D : Divisor A.X := Finsupp.single C 1
    ∃ (t s : A.divisorSections D) (ht : t ≠ 0) (hs : s ≠ 0),
      LinearIndependent k ![t, s] ∧ D.zeroDivisor s hs = D ∧ (D.zeroDivisor t ht) C = 0 := by
  classical
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  let D : Divisor A.X := Finsupp.single C 1
  let hD : 0 ≤ D := Finsupp.single_nonneg.mpr zero_le_one
  let s : A.divisorSections D := MMP.Threefold.Mori.oneSection hD
  obtain ⟨hs, hzero⟩ := zeroDivisor_oneSection D hD
  have hsn : (s : A.divisorSections D) ≠ 0 := hs
  obtain ⟨t, hli⟩ := exists_independent_with_prescribed_section (k := k)
    (V := (A.divisorSections D : Type u)) s hsn h
  have ht : t ≠ 0 := hli.ne_zero (0 : Fin 2)
  refine ⟨t, s, ht, hs, hli, hzero, ?_⟩
  let Z := D.zeroDivisor t ht
  have hZ : 0 ≤ Z := D.zeroDivisor_nonneg t ht
  by_contra hcoeff
  have hDle : D ≤ Z := by
    intro P
    by_cases heq : P = C
    · subst P
      change (Finsupp.single C (1 : ℤ)) C ≤ Z C
      rw [Finsupp.single_eq_same]
      have hpos : 0 < Z C := lt_of_le_of_ne (hZ C) (Ne.symm hcoeff)
      omega
    · simpa only [D, Finsupp.single_eq_of_ne heq, Finsupp.zero_apply] using hZ P
  have hreg := mem_zeroDivisorialSubmodule_of_le_zeroDivisor D t ht hDle
  let i0 := MMP.Mori.Divisor.structureSheafToDivisorialSheaf (le_refl (0 : Divisor A.X))
  haveI : IsIso i0 := MMP.Mori.Divisor.isIso_structureSheafToDivisorialSheaf_zero
  obtain ⟨r₀, hr⟩ := (ConcreteCategory.bijective_of_isIso (i0.app ⊤)).2
    (⟨(show D.divisorialSubmodule ⊤ from t).1, hreg⟩ : (0 : Divisor A.X).divisorialSubmodule ⊤)
  let r : Γ(A.X, ⊤) := r₀
  let ρ := (Scheme.ΓSpecIso (.of k)).inv ≫ A.s.appTop
  letI : IsIso ρ := structureSheaf_global_constants A.s
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso ρ).2 r
  apply (linearIndependent_fin2.mp hli).2 a
  change a • s = t
  apply Subtype.ext
  have hr' := congrArg Subtype.val hr
  change ((MMP.Mori.Divisor.structureSheafToDivisorialSheaf (le_refl (0 : Divisor A.X))).app ⊤ r).1 =
      (show D.divisorialSubmodule ⊤ from t).1 at hr'
  have hregular := (MMP.Mori.Divisor.coe_structureSheafToDivisorialSheaf_app
    (le_refl (0 : Divisor A.X)) ⊤ r).symm.trans hr'
  change (ρ a • MMP.Threefold.Mori.oneSection hD : D.divisorialSubmodule ⊤).1 = _
  rw [ha]
  change (r • (MMP.Mori.Divisor.structureSheafToDivisorialSheaf hD).app ⊤ (1 : Γ(A.X, ⊤)) :
    D.divisorialSubmodule ⊤).1 = _
  have hscalar : r • (MMP.Mori.Divisor.structureSheafToDivisorialSheaf hD).app ⊤
        (1 : Γ(A.X, ⊤)) = (MMP.Mori.Divisor.structureSheafToDivisorialSheaf hD).app ⊤ r := by
    let i := MMP.Mori.Divisor.structureSheafToDivisorialSheaf hD
    let u : Γ(MMP.Mori.structureSheafModule A.X, ⊤) := (1 : Γ(A.X, ⊤))
    have hunit : r • u = (show Γ(MMP.Mori.structureSheafModule A.X, ⊤) from r) := by
      change r * 1 = r
      exact mul_one r
    exact (Scheme.Modules.Hom.app_smul i r u).symm.trans (congrArg (i.app ⊤) hunit)
  exact (congrArg Subtype.val hscalar).trans
    ((MMP.Mori.Divisor.coe_structureSheafToDivisorialSheaf_app hD ⊤ r).trans hregular)

end CastelnuovoSurface

end DelPezzo
