import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Pi
import FanoThreefolds.RecognitionSectionsMember
import MMP.AlgebraicGeometry.Bertini.ReducedGeneralMember
import FanoThreefolds.IntrinsicGeneration

section


open scoped BigOperators

namespace FanoThreefolds

/-- A nonempty principal open in an affine coefficient space over an infinite
field meets the simultaneous complement of finitely many proper linear subspaces. -/
theorem fixedReducedPair_coefficientAvoidance {k σ ι : Type*} [Field k] [Infinite k]
    [Fintype σ] [Fintype ι] (Q : MvPolynomial σ k) (hQ : Q ≠ 0)
    (P : ι → Submodule k (σ → k)) (hP : ∀ i, P i ≠ ⊤) :
    ∃ c : σ → k, MvPolynomial.eval c Q ≠ 0 ∧ ∀ i, c ∉ P i := by
  classical
  choose φ nonzero kills using fun i => (P i).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hP i))
  let L (i : ι) : MvPolynomial σ k :=
    ∑ j, MvPolynomial.X j * MvPolynomial.C (φ i (Pi.single j 1))
  have value (i : ι) (x : σ → k) : MvPolynomial.eval x (L i) = φ i x := by
    simp only [L, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hL (i : ι) : L i ≠ 0 := by
    intro h
    apply nonzero i
    apply LinearMap.ext
    intro x
    change φ i x = 0
    exact (value i x).symm.trans ((congrArg (MvPolynomial.eval x) h).trans (map_zero _))
  let T := Q * ∏ i, L i
  have hT : T ≠ 0 := mul_ne_zero hQ (Finset.prod_ne_zero_iff.mpr fun i _ => hL i)
  obtain ⟨c,hc⟩ : ∃ c : σ → k, MvPolynomial.eval c T ≠ 0 := by
    by_contra! H
    exact hT (MvPolynomial.funext fun c => (H c).trans (map_zero (MvPolynomial.eval c)).symm)
  have H : MvPolynomial.eval c Q ≠ 0 ∧ ∀ i, φ i c ≠ 0 := by
    simpa only [T, map_mul, map_prod, value, mul_ne_zero_iff,
      Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left] using hc
  exact ⟨c, H.1, fun i hi => H.2 i (LinearMap.mem_ker.mp (kills i hi))⟩

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule baseRingHom)
open MMP.Threefold.Bridges (systemSection)

universe u
namespace FanoThreefolds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] recognitionDivisorInvertible globalSectionsModule

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] {n : ℕ}

private theorem reducedPair_coordinate (a : Fin (n+1) → Γ(L, ⊤)) (i : Fin (n+1)) :
    systemSection (k := k) a (Pi.single i 1) = a i := by
  classical
  rw [MMP.Threefold.Bridges.systemSection_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [Pi.single_eq_of_ne hji]; simp
  · simp

/-- Coefficients whose section vanishes in the fibre at a specified (possibly
nonclosed) point form a linear subspace over the original field. -/
private noncomputable def reducedPair_badSpace (a : Fin (n+1) → Γ(L, ⊤)) (x : X) :
    Submodule k (Fin (n+1) → k) where
  carrier := {c | (L.presheaf.Γgerm x).hom (systemSection a c) ∈ Stacks.ModuleStalk.maximalSmul L x}
  zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact Submodule.zero_mem _
  add_mem' {p q} hp hq := by
    change (L.presheaf.Γgerm x).hom (systemSection (k := k) a (p + q)) ∈ Stacks.ModuleStalk.maximalSmul L x
    rw [map_add, map_add]
    exact Submodule.add_mem _ hp hq
  smul_mem' c p hp := by
    change (L.presheaf.Γgerm x).hom (systemSection (k := k) a (c • p)) ∈ Stacks.ModuleStalk.maximalSmul L x
    rw [map_smul]
    exact Eq.mpr (congrArg (· ∈ Stacks.ModuleStalk.maximalSmul L x)
      (Stacks.ModuleStalk.Γgerm_smul L x (baseRingHom k X c) (systemSection a p)))
      (Submodule.smul_mem _ _ hp)

/-- A finite generating system on a reduced characteristic-zero scheme has an
actual reduced member simultaneously avoiding any finite set of specified points. -/
theorem fixedReducedPair_member [CharZero k] [IsReduced X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    (a : Fin (n+1) → Γ(L, ⊤)) (gen : Stacks.ProjectiveFromSections.GeneratesStalks a)
    (T : Set X) (finite : T.Finite) :
    ∃ v : Γ(L, ⊤), IsReduced (zeroScheme X L v).subscheme ∧
      ∀ x ∈ T, x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X L v := by
  classical
  letI := finite.fintype
  have cover : ∀ x : X, ∃ c : Fin (n+1) → k,
      x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X L (systemSection a c) := by
    intro x
    obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks a gen x
    refine ⟨Pi.single i 1, ?_⟩
    rw [reducedPair_coordinate]
    exact hi
  obtain ⟨Q,hQ,good⟩ := MMP.Threefold.Bridges.exists_polynomial_isReduced_zeroScheme (k := k) a
    (eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr (cover x))
  let bad (x : T) := reducedPair_badSpace (k := k) a x.1
  have proper (x : T) : bad x ≠ ⊤ := by
    obtain ⟨c, hc⟩ := cover x
    intro eq
    have mem : c ∈ bad x := by rw [eq]; exact Submodule.mem_top
    exact (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff X L _ x.1).mp hc mem
  obtain ⟨c,eval,away⟩ := fixedReducedPair_coefficientAvoidance Q hQ bad proper
  exact ⟨systemSection a c, good c eval, fun x hx =>
    (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff X L _ x).mpr (away ⟨x,hx⟩)⟩

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance fixedReducedPairMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Two members of the original complete polarization cut out a reduced Cartier
surface and, on it, a reduced Cartier curve, over the original field. -/
theorem intrinsicCubic_exists_reducedRegularPair {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) :
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧
      let D := zeroScheme X H (t.eval (op ⊤))
      let G := (Scheme.Modules.pullback D.subschemeι).obj H
      letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧ IsReduced D.subscheme ∧
        ∃ b : Γ(H, ⊤),
          let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
          IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z ∧
            IsReduced (zeroScheme D.subscheme G (z.eval (op ⊤))).subscheme := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  letI : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType s)
  letI : QuasiCompact (X ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact s)
  letI : Module k Γ(H, ⊤) := Module.compHom _ (baseRingMap s)
  letI := moduleFinite_sections_of_isProper s H
  have count := recognitionSectionCount s hd H ample square cube
  have rank : Module.finrank k Γ(H, ⊤) = 5 := by
    unfold globalSectionsOverField at count
    rw [appLE_top_top_eq_appTop] at count
    exact count
  let B := Module.finBasisOfFinrankEq k Γ(H, ⊤) rank
  have spans (x : Γ(H, ⊤)) :
      x ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin 5) => B i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (B.mem_span x)
  let v (i : Fin 5) : Γ(H, ⊤) := B i
  have gen : Stacks.ProjectiveFromSections.GeneratesStalks v := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top s H _ spans
      (intrinsicCubicGlobalGeneration_proved k X s hd H ample square cube)
  obtain ⟨a,redA,awayA⟩ := fixedReducedPair_member (k := k) (n := 4) v gen
    {genericPoint X} (Set.finite_singleton _)
  have ha : a ≠ 0 := by
    have h := (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff X H a _).mp
      (awayA (genericPoint X) (Set.mem_singleton _))
    intro eq
    exact h (by rw [eq, map_zero]; exact Submodule.zero_mem _)
  let t := Stacks.SheafOfModules.sectionsOfTop H a
  have ht : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top H a
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  letI : IsReduced D.subscheme :=
    (congrArg (fun w : Γ(H, ⊤) => IsReduced (zeroScheme X H w).subscheme) ht).mpr redA
  have first := recognitionFundamentalMemberRestriction s hd H ample square cube t (ht.trans_ne ha)
  refine ⟨t, ht.trans_ne ha, first.1, inferInstanceAs (IsReduced D.subscheme), ?_⟩
  let p := D.subschemeι ≫ s
  letI : D.subscheme.Over (Spec (.of k)) := ⟨p⟩
  letI : LocallyOfFiniteType (D.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (D.subschemeι ≫ s))
  letI : QuasiCompact (D.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (D.subschemeι ≫ s))
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian D.subscheme := ⟨⟩
  let w (i : Fin 5) : Γ(G, ⊤) := pullbackGlobalSections D.subschemeι H (v i)
  have genD : Stacks.ProjectiveFromSections.GeneratesStalks w := by
    apply Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem
    intro x
    obtain ⟨i,hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks v gen
      (D.subschemeι x)
    refine ⟨i, ?_⟩
    change x ∈ Stacks.NonvanishingOpen.nonvanishingOpen D.subscheme G
      (pullbackGlobalSections D.subschemeι H (v i))
    rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections]
    exact hi
  obtain ⟨c,redC,awayC⟩ := fixedReducedPair_member (k := k) (n := 4) w genD
    (Stacks.Divisors.schemeAssociatedPoints D.subscheme) (Stacks.Divisors.finite_schemeAssociatedPoints _)
  obtain ⟨b,hb⟩ := first.2.2.1 c
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  have hz : z.eval (op ⊤) = c := (Stacks.SheafOfModules.sectionsOfTop_eval_top G _).trans hb
  refine ⟨b, (Stacks.Divisors.isRegularSection_iff_forall_associatedPoint_notMem_maximalSmul G z).mpr ?_,
    (congrArg (fun h : Γ(G, ⊤) => IsReduced (zeroScheme D.subscheme G h).subscheme) hz).mpr redC⟩
  intro x hx
  rw [hz]
  exact (Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff D.subscheme G c x).mp (awayC x hx)

end FanoThreefolds

end

section


open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
universe u

namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance pairLengthsMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Two actual members meet regularly, with local length one at every
generic point of the intersection, over the original field. -/
theorem intrinsicCubic_exists_multiplicityOnePair {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (square : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
    (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 3) :
    ∃ t : H.sections, t.eval (op ⊤) ≠ 0 ∧
      let D := zeroScheme X H (t.eval (op ⊤))
      let G := (Scheme.Modules.pullback D.subschemeι).obj H
      letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
      IsRegularSection X.sheaf.obj X.ringCatSheaf.property t ∧ IsReduced D.subscheme ∧
        ∃ b : Γ(H, ⊤),
          let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
          let C := zeroScheme D.subscheme G (z.eval (op ⊤))
          IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.property z ∧
            ∀ η : genericPoints C.subscheme,
              Module.length (C.subscheme.presheaf.stalk η.1) (C.subscheme.presheaf.stalk η.1) = 1 := by
  obtain ⟨t, ht, rt, redD, b, rb, redC⟩ := intrinsicCubic_exists_reducedRegularPair s hd H ample square cube
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  exact ⟨t, ht, rt, redD, b, rb,
    (smoothCartierPair_reduced_iff_genericPointLength_one s D
      ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).mpr rt) C
      ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection D.subscheme G z).mpr rb)).mp redC⟩

end FanoThreefolds

end
