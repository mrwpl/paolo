import FanoThreefolds.PanelEAnticanonical
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesCutInjective
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemePower
import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.Basic
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize
import FanoThreefolds.PanelESectionJets
import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.JetFinrank
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.Spec

section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.ImmersionEvaluationSurjective (baseGerm)
open Stacks.Chow.BertiniChain (familyCut)
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The original ground-field constants in global functions and their restriction to a chart. -/
noncomputable def pairGroundTop (s : X ⟶ Spec (.of k)) : k →+* Γ(X,⊤) :=
  s.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

noncomputable def pairGroundOn (s : X ⟶ Spec (.of k)) (U : X.Opens) : k →+* Γ(X,U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (pairGroundTop s)

theorem germ_pairGroundOn (s : X ⟶ Spec (.of k)) (U : X.Opens)
    (x : X) (hx : x ∈ U) (c : k) :
    (X.presheaf.germ U x hx).hom (pairGroundOn s U c) = baseGerm s x c := by
  change X.presheaf.germ U x hx (X.presheaf.map (homOfLE le_top).op
    (s.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = _
  rw [TopCat.Presheaf.germ_res_apply]
  rfl

/-- Two sections of the original system over the chosen affine parameter point. -/
noncomputable def originalPairSections (s : X ⟶ Spec (.of k)) (A : X.Modules)
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) : Fin 2 → Γ(A,⊤) :=
  fun i => v i.castSucc - pairGroundTop s (p i) • v 2

theorem restrict_originalPair (s : X ⟶ Spec (.of k)) (A : X.Modules)
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) (i : Fin 2) (U : X.Opens) :
    A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (originalPairSections s A v p i) =
      A.presheaf.map (homOfLE le_top).op (v i.castSucc) -
        pairGroundOn s U (p i) • A.presheaf.map (homOfLE le_top).op (v 2) := by
  unfold originalPairSections
  rw [map_sub, Scheme.Modules.map_smul]
  rfl

variable (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
  (v : Fin 3 → Γ(A,⊤))

/-- Division by the last section, in the actual ring of an open where it is a generator. -/
noncomputable def pairChartRatio (U : X.Opens) (hU : U ≤ nonvanishingOpen X A (v 2))
    (i : Fin 2) : Γ(X,U) :=
  (Stacks.NonvanishingSpelling.existsUnique_smul_eq X A (v 2) hU
    (A.presheaf.map (homOfLE le_top).op (v i.castSucc))).exists.choose

theorem pairChartRatio_smul (U : X.Opens) (hU : U ≤ nonvanishingOpen X A (v 2))
    (i : Fin 2) :
    pairChartRatio A v U hU i • A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (v 2) =
      A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (v i.castSucc) :=
  (Stacks.NonvanishingSpelling.existsUnique_smul_eq X A (v 2) hU
    (A.presheaf.map (homOfLE le_top).op (v i.castSucc))).exists.choose_spec

/-- On every affine open where the denominator is a generator, the original two section
equations have exactly the ideal of the fibre of the two ratio functions. -/
theorem originalPair_chartIdeal (s : X ⟶ Spec (.of k)) (p : Fin 2 → k)
    (U : X.affineOpens) (hU : U.1 ≤ nonvanishingOpen X A (v 2)) :
    (familyCut A (originalPairSections s A v p)).ideal U =
      Ideal.span (Set.range fun i => pairChartRatio A v U.1 hU i - pairGroundOn s U.1 (p i)) := by
  have equation (i : Fin 2) :
      (Stacks.Divisors.zeroScheme X A (originalPairSections s A v p i)).ideal U =
        Ideal.span {pairChartRatio A v U.1 hU i - pairGroundOn s U.1 (p i)} := by
    apply zeroScheme_ideal_eq_span_singleton_of_bijective_smul X A _ U
      (A.presheaf.map (homOfLE le_top).op (v 2))
      (Stacks.NonvanishingSpelling.bijective_smul X A (v 2) hU)
    rw [restrict_originalPair,sub_smul,pairChartRatio_smul]
  rw [familyCut,Scheme.IdealSheafData.ideal_iSup,iSup_apply]
  simp_rw [equation]
  rw [Submodule.iSup_span,Set.iUnion_singleton_eq_range]

/-- Coefficient of an actual section in any affine frame at the original point. -/
noncomputable def pairFrameGerm (U : X.affineOpens)
    (e : Γ(A,U.1) ≃ₗ[Γ(X,U.1)] Γ(X,U.1)) (x : X) (hx : x ∈ U.1)
    (t : Γ(A,⊤)) : X.presheaf.stalk x :=
  (X.presheaf.germ U.1 x hx).hom (e (A.presheaf.map (homOfLE le_top).op t))

/-- In a frame which is regular at a base point, the two actual germs have the same
linear parameter change, with the scalar embedded by the original structure map. -/
theorem originalPair_frameGerm (s : X ⟶ Spec (.of k)) (p : Fin 2 → k) (i : Fin 2)
    (U : X.affineOpens) (e : Γ(A,U.1) ≃ₗ[Γ(X,U.1)] Γ(X,U.1))
    (x : X) (hx : x ∈ U.1) :
    pairFrameGerm A U e x hx (originalPairSections s A v p i) =
      pairFrameGerm A U e x hx (v i.castSucc) -
        baseGerm s x (p i) * pairFrameGerm A U e x hx (v 2) := by
  unfold pairFrameGerm
  rw [restrict_originalPair]
  let a : Γ(A,U.1) := A.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (v i.castSucc)
  let b : Γ(A,U.1) := A.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op (v 2)
  let r : Γ(X,U.1) := pairGroundOn s U.1 (p i)
  let g := (X.presheaf.germ U.1 x hx).hom
  have linear : e (a - r • b) = e a - r * e b :=
    (map_sub e a (r • b)).trans (congrArg (fun z : Γ(X,U.1) => e a - z)
      ((e.map_smul r b).trans (smul_eq_mul r (e b))))
  have scalar : g r = baseGerm s x (p i) := germ_pairGroundOn s U.1 x hx (p i)
  change g (e (a - r • b)) = g (e a) - baseGerm s x (p i) * g (e b)
  rw [linear,map_sub,map_mul,scalar]

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.Chow.BertiniChain (familyCut)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem pairGroundOn_over {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (U : X.affineOpens) :
    U.2.fromSpec ≫ s = Spec.map (CommRingCat.ofHom (pairGroundOn s U.1)) := by
  have top : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (pairGroundTop s)) = s := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop) = s
    rw [Spec.map_comp,← Scheme.toSpecΓ_naturality_assoc,toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  calc
    U.2.fromSpec ≫ s =
        U.2.fromSpec ≫ X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (pairGroundTop s)) := by rw [top]
    _ = _ := by rw [IsAffineOpen.fromSpec_toSpecΓ_assoc,← Spec.map_comp]; rfl

/-- The canonical open affine chart of the simultaneous zero scheme, with the original
structure morphism to Spec k, is the Cartesian fibre over `p` of the two actual ratios.
The chart arrow is the one in the standard affine cover of the closed subscheme. -/
theorem originalPair_chart_isPullback {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) (U : X.affineOpens)
    (hU : U.1 ≤ nonvanishingOpen X A (v 2)) :
    letI : Algebra k Γ(X,U.1) := (pairGroundOn s U.1).toAlgebra
    let W := familyCut A (originalPairSections s A v p)
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (W.ideal U))))
      (W.subschemeCover.f U ≫ W.subschemeι ≫ s)
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) (pairChartRatio A v U.1 hU)).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval p))) := by
  letI : Algebra k Γ(X,U.1) := (pairGroundOn s U.1).toAlgebra
  let W := familyCut A (originalPairSections s A v p)
  have overK : W.subschemeCover.f U ≫ W.subschemeι ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X,U.1) ⧸ W.ideal U))) := by
    rw [← Category.assoc,W.subschemeCover_map_subschemeι,W.glueDataObjι_ι,
      Category.assoc,pairGroundOn_over,← Spec.map_comp]
    rfl
  change IsPullback _ (W.subschemeCover.f U ≫ W.subschemeι ≫ s) _ _
  rw [overK]
  have equations : W.ideal U =
      Ideal.span (Set.range fun i => pairChartRatio A v U.1 hU i - algebraMap k Γ(X,U.1) (p i)) :=
    originalPair_chartIdeal A v s p U hU
  let fibre (I : Ideal Γ(X,U.1)) : Prop :=
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Γ(X,U.1) ⧸ I))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) (pairChartRatio A v U.1 hU)).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval p)))
  exact (congrArg fibre equations).mpr (affinePairCut_isPullback (pairChartRatio A v U.1 hU) p)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Stacks.ImmersionEvaluationSurjective (baseGerm)
open Stacks.Chow.BertiniChain (familyCut)

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def pairFrameJet {X : Scheme.{u}} (A : X.Modules)
    (U : X.affineOpens) (e : Γ(A,U.1) ≃ₗ[Γ(X,U.1)] Γ(X,U.1))
    (x : X) (hx : x ∈ U.1) (t : Γ(A,⊤)) :
    X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x) ^ 2 :=
  Ideal.Quotient.mk _ (pairFrameGerm A U e x hx t)

theorem originalPair_frameJet {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k) (i : Fin 2)
    (U : X.affineOpens) (e : Γ(A,U.1) ≃ₗ[Γ(X,U.1)] Γ(X,U.1)) (x : X) (hx : x ∈ U.1) :
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
    pairFrameJet A U e x hx (originalPairSections s A v p i) =
      pairFrameJet A U e x hx (v i.castSucc) - p i • pairFrameJet A U e x hx (v 2) := by
  letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
  unfold pairFrameJet
  rw [originalPair_frameGerm,map_sub,map_mul,Algebra.smul_def]
  rfl

private theorem span_range_two {R : Type*} [CommRing R] (x : Fin 2 → R) :
    Ideal.span (Set.range x) = Ideal.span {x 0} ⊔ Ideal.span {x 1} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨i,rfl⟩
    fin_cases i
    · exact (le_sup_left : Ideal.span {x 0} ≤ Ideal.span {x 0} ⊔ Ideal.span {x 1})
        (Ideal.subset_span (Set.mem_singleton (x 0)))
    · exact (le_sup_right : Ideal.span {x 1} ≤ Ideal.span {x 0} ⊔ Ideal.span {x 1})
        (Ideal.subset_span (Set.mem_singleton (x 1)))
  · apply sup_le
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨0,rfl⟩)
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨1,rfl⟩)

/-- On the actual closed two-section cut, independence of the two original-field
first jets in an affine frame makes the actual local ring regular. -/
theorem originalPair_regularAt_of_independentJets {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s] (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (v : Fin 3 → Γ(A,⊤)) (p : Fin 2 → k)
    (j : Y ⟶ X) [IsClosedImmersion j] (equations : j.ker = familyCut A (originalPairSections s A v p))
    (y : Y) (closed : IsClosed ({j y} : Set X)) (U : X.affineOpens) (hy : j y ∈ U.1)
    (e : Γ(A,U.1) ≃ₗ[Γ(X,U.1)] Γ(X,U.1)) :
    let x := j y
    letI : Algebra k (X.presheaf.stalk x) := (baseGerm s x).toAlgebra
    let l := fun i => pairFrameJet A U e x hy (v i)
    l 0 - p 0 • l 2 ≠ 0 → l 1 - p 1 • l 2 ∉ k ∙ (l 0 - p 0 • l 2) →
      IsRegularLocalRing (Y.presheaf.stalk y) := by
  let R := X.presheaf.stalk (j y)
  letI : Algebra k R := (baseGerm s (j y)).toAlgebra
  letI : IsRegularLocalRing R := isRegularLocalRing_stalk_of_smooth_over_field s (j y)
  let w := originalPairSections s A v p
  let f := fun i : Fin 2 => pairFrameGerm A U e (j y) hy (w i)
  let φ := (j.stalkMap y).hom
  have hk : RingHom.ker φ = Ideal.span (Set.range f) := by
    rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion j y,equations]
    exact Stacks.Chow.BertiniChain.stalk_familyCut_eq_span A w (j y) U hy e
  have hm (i : Fin 2) : f i ∈ maximalIdeal R := by
    apply IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)
    rw [hk]
    exact Ideal.subset_span ⟨i,rfl⟩
  have rational (r : R) : ∃ c : k, r - algebraMap k R c ∈ maximalIdeal R := by
    have onto : Function.Surjective (algebraMap k (ResidueField R)) :=
      (bijective_algebraMap_residueField_of_isClosed s (j y) closed).2
    obtain ⟨c,hc⟩ := onto (residue R r)
    refine ⟨c,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change algebraMap R (ResidueField R) (r - algebraMap k R c) = 0
    rw [map_sub, ← IsScalarTower.algebraMap_apply k R (ResidueField R), hc,
      IsLocalRing.ResidueField.algebraMap_eq R, sub_self]
  refine fun first second => regularLocal_of_pairJets rational φ (j.stalkMap_surjective y)
    (f 0) (f 1) (hm 0) (hm 1) (hk.trans (span_range_two f)) ?_ ?_
  · change pairFrameJet A U e (j y) hy (w 0) ≠ 0
    rw [originalPair_frameJet]
    exact first
  · change pairFrameJet A U e (j y) hy (w 1) ∉ k ∙ pairFrameJet A U e (j y) hy (w 0)
    rw [originalPair_frameJet,originalPair_frameJet]
    exact second

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Submodule
universe u v w
namespace FanoThreefolds.PanelE

private noncomputable def pairBivariate {k : Type*} [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X,Polynomial.X]

private theorem pairBivariate_eval {k : Type*} [Field k] (a b : k)
    (P : MvPolynomial (Fin 2) k) :
    ((pairBivariate P).map (Polynomial.evalRingHom a)).eval b = MvPolynomial.eval ![a,b] P := by
  let φ := (Polynomial.evalRingHom b).comp
    ((Polynomial.mapRingHom (Polynomial.evalRingHom a)).comp (pairBivariate (k := k)).toRingHom)
  have equal : φ = MvPolynomial.eval ![a,b] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ((pairBivariate (MvPolynomial.C c)).map (Polynomial.evalRingHom a)).eval b = _
      rw [pairBivariate,MvPolynomial.aeval_C,MvPolynomial.eval_C]
      change ((Polynomial.C (Polynomial.C c)).map (Polynomial.evalRingHom a)).eval b = c
      simp
    · intro i
      change ((pairBivariate (MvPolynomial.X i)).map (Polynomial.evalRingHom a)).eval b = _
      rw [pairBivariate,MvPolynomial.aeval_X,MvPolynomial.eval_X]
      fin_cases i <;> simp
  exact DFunLike.congr_fun equal P

/-- Simultaneous first-jet avoidance is possible inside an actual nonempty scheme open
of the affine parameter plane, with a point defined over the original infinite field. -/
theorem exists_pairParameters_in_open {k : Type u} [Field k] [Infinite k]
    {Z : Type v} [Finite Z] (V : Z → Type w) [∀ z, AddCommGroup (V z)] [∀ z, Module k (V z)]
    (l : ∀ z, Fin 3 → V z) (rank : ∀ z, 2 ≤ Module.finrank k (span k (Set.range (l z))))
    (U : (Spec (.of (MvPolynomial (Fin 2) k))).Opens) (hu : U.1.Nonempty) :
    ∃ p : Fin 2 → k, Set.range (Spec.map (CommRingCat.ofHom (MvPolynomial.eval p))) ⊆ U.1 ∧
      ∀ z, l z 0 - p 0 • l z 2 ≠ 0 ∧
        l z 1 - p 1 • l z 2 ∉ k ∙ (l z 0 - p 0 • l z 2) := by
  classical
  obtain ⟨x,hx⟩ := hu
  obtain ⟨_,⟨P,rfl⟩,hxP,hPU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.2
  have hP : P ≠ 0 := by
    intro h
    exact (PrimeSpectrum.mem_basicOpen P x).mp hxP (h ▸ x.asIdeal.zero_mem)
  have hbiv : pairBivariate P ≠ 0 := by
    intro e
    apply hP
    apply MvPolynomial.funext
    intro w
    have hw : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
    rw [← hw,← pairBivariate_eval,e]
    simp
  obtain ⟨a,b,eval,hjets⟩ := exists_pairParameters_independentJets V l rank (pairBivariate P) hbiv
  refine ⟨![a,b],?_,hjets⟩
  rintro _ ⟨t,rfl⟩
  apply hPU
  apply (PrimeSpectrum.mem_basicOpen P _).mpr
  change MvPolynomial.eval ![a,b] P ∉ t.asIdeal
  have ht : t = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
  rw [ht,PrimeSpectrum.asIdeal_bot,Submodule.mem_bot,← pairBivariate_eval]
  exact eval

end FanoThreefolds.PanelE

end
