import FanoThreefolds.RecognitionSectionsMember
import StacksFrontier.AlgebraicGeometry.SectionsToProjectiveSpace.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.UnitTuple
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
import FanoThreefolds.PanelBLinearSubstitution
import Mathlib.Tactic.Module
import FanoThreefolds.PanelBRestartConstructionSplit
import FanoThreefolds.QuadricsNumericsPolynomial
import FanoThreefolds.DoubleSolidGenerationDegree
import FanoThreefolds.QuadricsEquations
import Mathlib.Tactic.LinearCombination
import FanoThreefolds.DoubleSolidGenerationFinite
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AffineTarget
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.FieldTarget
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import FanoThreefolds.PanelBPluckerComparison
import FanoThreefolds.PanelBRestartConstructionBoundaryCharts
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Smooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

section
section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)

universe u
namespace FanoThreefolds.PanelB.Projection
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible

noncomputable abbrev PlaneSix (k : Type u) [Field k] := AlgebraicGeometry.Proj (polyGrading k 6)

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (H : X.Modules)
  [Stacks.Ample.IsInvertibleModule X H] (b : Fin 7 → Γ(H, ⊤))
  (gen : Stacks.ProjectiveFromSections.GeneratesStalks b)

/-- The chosen seven generating sections give a map to the literal polynomial P⁶ over k. -/
noncomputable def sevenSectionsMap : X ⟶ PlaneSix k :=
  Stacks.ProjectiveFromSections.toProjectiveSpaceOver b gen s ≫ (polynomialComparison k 6).iso.hom

theorem sevenSectionsMap_over :
    sevenSectionsMap s H b gen ≫ projToSpecCoeff k 6 = s := by
  rw [sevenSectionsMap, Category.assoc,
    Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff]
  exact Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst b gen s

end FanoThreefolds.PanelB.Projection
end
end

section
section
open AlgebraicGeometry CategoryTheory Stacks.ProjectiveSpaceModuli
open Stacks.ProjectiveFromSections
universe u
namespace FanoThreefolds.PanelB.Projection

/-- Functions giving the last coordinate point, functorially on every test scheme. -/
noncomputable def lastCoordinates (T : Scheme.{u}) (i : Fin 7) : Γ(T, ⊤) :=
  if i = Fin.last 6 then 1 else 0

theorem lastCoordinates_span (T : Scheme.{u}) : Ideal.span (Set.range (lastCoordinates T)) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).2
  exact Ideal.subset_span ⟨Fin.last 6, if_pos rfl⟩

noncomputable def lastTuple (T : Scheme.{u}) : GeneratingTuple T 6 :=
  unitTuple (lastCoordinates T) (lastCoordinates_span T)

theorem pulled_lastTuple {T S : Scheme.{u}} (g : T ⟶ S) :
    Isomorphic (pullbackTuple g (lastTuple S)) (lastTuple T) := by
  obtain ⟨e,he⟩ := isomorphic_pullbackTuple_unitTuple g (lastCoordinates S) (lastCoordinates_span S)
  refine ⟨e, fun i => (he i).trans ?_⟩
  change g.appTop (lastCoordinates S i) = lastCoordinates T i
  by_cases hi : i = Fin.last 6 <;> simp [lastCoordinates, hi]

/-- A generating tuple is identified with the coordinate tuple exactly when its first six
sections vanish. The isomorphism sends one to its seventh section. -/
theorem isomorphic_lastTuple_iff {T : Scheme.{u}} (t : GeneratingTuple T 6) :
    Isomorphic (lastTuple T) t ↔ ∀ i : Fin 6, t.coord i.castSucc = 0 := by
  constructor
  · rintro ⟨e,coord⟩ i
    have hz : (lastTuple T).coord i.castSucc = 0 := by
      change lastCoordinates T i.castSucc = 0
      exact if_neg (Fin.castSucc_ne_last i)
    simpa only [hz, map_zero] using (coord i.castSucc).symm
  · intro h
    have hz (i : Fin 7) (hi : i ≠ Fin.last 6) : t.coord i = 0 :=
      Fin.lastCases (motive := fun j => j ≠ Fin.last 6 → t.coord j = 0)
        (fun ne => (ne rfl).elim) (fun j _ => h j) i hi
    have nv (x : T) : x ∈ Stacks.NonvanishingOpen.nonvanishingOpen T t.bundle (t.coord (Fin.last 6)) := by
      obtain ⟨i,hi⟩ := exists_mem_nvCover_of_generatesStalks t.coord t.generates x
      by_cases eqi : i = Fin.last 6
      · subst i
        exact hi
      · change x ∈ Stacks.Ample.nonvanishingLocus t.bundle (t.coord i) at hi
        rw [hz i eqi, Stacks.Ample.nonvanishingLocus_zero] at hi
        exact hi.elim
    let φ : Stacks.Ample.unitModule T ⟶ t.bundle := t.bundle.unitHomEquiv.symm (Stacks.Divisors.sectionsOfTop t.bundle (t.coord (Fin.last 6)))
    have hφ : IsIso φ := isIso_unitHomEquiv_symm_sectionsOfTop t.bundle (t.coord (Fin.last 6)) nv
    have one : Scheme.Modules.Hom.app φ ⊤ (show Γ(Stacks.Ample.unitModule T, ⊤) from (1 : Γ(T, ⊤))) = t.coord (Fin.last 6) := by
      refine (Scheme.Modules.unitHomEquiv_symm_app_apply t.bundle _ ⊤ 1).trans ?_
      rw [one_smul, Stacks.Divisors.sectionsOfTop_eval_top]
      change t.bundle.presheaf.map (𝟙 _) _ = _
      rw [t.bundle.presheaf.map_id]
      rfl
    refine ⟨@asIso _ _ _ _ φ hφ, fun i => ?_⟩
    change Scheme.Modules.Hom.app φ ⊤ (show Γ(Stacks.Ample.unitModule T, ⊤) from lastCoordinates T i) = t.coord i
    by_cases hi : i = Fin.last 6
    · subst i
      have last : lastCoordinates T (Fin.last 6) = (1 : Γ(T,⊤)) := if_pos rfl
      rw [last]
      exact one
    · rw [hz i hi]
      have other : lastCoordinates T i = (0 : Γ(T,⊤)) := if_neg hi
      rw [other]
      exact (φ.val.app (Opposite.op ⊤)).hom.map_zero

private theorem class_pullback {X T : Scheme.{u}} (g : T ⟶ X) (t : GeneratingTuple X 6) :
    pointsEquiv T 6 (g ≫ (pointsEquiv X 6).symm ⟦t⟧) = ⟦pullbackTuple g t⟧ := by
  change pointsOfHom _ = _
  rw [pointsOfHom_comp]
  change pullbackPoints g (pointsEquiv X 6 ((pointsEquiv X 6).symm ⟦t⟧)) = _
  rw [Equiv.apply_symm_apply, pullbackPoints_mk]

theorem compare_tuple_maps {X S T : Scheme.{u}} (f : T ⟶ X) (a : T ⟶ S)
    (b : GeneratingTuple X 6) :
    f ≫ (pointsEquiv X 6).symm ⟦b⟧ = a ≫ (pointsEquiv S 6).symm ⟦lastTuple S⟧ ↔
      ∀ i : Fin 6, (pullbackTuple f b).coord i.castSucc = 0 := by
  let t := pullbackTuple f b
  let v := pullbackTuple a (lastTuple S)
  have hv : Isomorphic v (lastTuple T) := pulled_lastTuple a
  constructor
  · intro e
    have h : Isomorphic t v := Quotient.exact ((class_pullback f b).symm.trans
      ((congrArg (pointsEquiv T 6) e).trans (class_pullback a _)))
    exact (isomorphic_lastTuple_iff t).1 (isomorphic_symm (isomorphic_trans h hv))
  · intro h
    have ht : Isomorphic (lastTuple T) t := (isomorphic_lastTuple_iff t).2 h
    apply (pointsEquiv T 6).injective
    rw [class_pullback, class_pullback]
    exact Quotient.sound (isomorphic_symm (isomorphic_trans hv ht))

end FanoThreefolds.PanelB.Projection
end

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceModuli
universe u
namespace FanoThreefolds.PanelB.Projection
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.Ample.isInvertibleModule_unit

/-- The actual original-field point with coordinates (0,0,0,0,0,0,1) in polynomial P⁶. -/
noncomputable def lastPoint (k : Type u) [Field k] : Spec (.of k) ⟶ PlaneSix k :=
  let S := Spec (CommRingCat.of k)
  sevenSectionsMap (𝟙 S) (Stacks.Ample.unitModule S) (lastCoordinates S)
    (generatesStalks_of_span_eq_top _ (lastCoordinates_span S))

@[reassoc] theorem lastPoint_base (k : Type u) [Field k] :
    lastPoint k ≫ projToSpecCoeff k 6 = 𝟙 _ :=
  sevenSectionsMap_over _ _ _ _

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (H : X.Modules)
  [Stacks.Ample.IsInvertibleModule X H] (b : Fin 7 → Γ(H, ⊤)) (gen : GeneratesStalks b)

set_option maxHeartbeats 700000 in
/-- Universal test on arbitrary schemes, so the fibre comparison detects nilpotents as well. -/
theorem at_lastPoint_iff {Y : Scheme.{u}} (g : Y ⟶ X) :
    g ≫ sevenSectionsMap s H b gen = (g ≫ s) ≫ lastPoint k ↔
      ∀ i : Fin 6, pullbackGlobalSections g H (b i.castSucc) = 0 := by
  let S := Spec (CommRingCat.of k)
  let B := GeneratingTuple.mk' H b gen
  let v : Fin 7 → Γ(Stacks.Ample.unitModule S,⊤) := lastCoordinates S
  let hg : GeneratesStalks (L := Stacks.Ample.unitModule S) v :=
    Stacks.ProjectiveSpaceModuli.generatesStalks_of_span_eq_top v (lastCoordinates_span S)
  let φ := toProjectiveSpaceOver b gen s
  let c := toProjectiveSpaceOver (L := Stacks.Ample.unitModule S) (n := 6) v hg (𝟙 S)
  let e := (polynomialComparison k 6).iso
  have absMap := compare_tuple_maps g (g ≫ s) B
  have eB : (pointsEquiv X 6).symm ⟦B⟧ = toProjectiveSpaceAtUniverse b gen :=
    pointsEquiv_symm_mk' b gen
  have eC : (pointsEquiv S 6).symm ⟦lastTuple S⟧ =
      toProjectiveSpaceAtUniverse (L := Stacks.Ample.unitModule S) (n := 6) v hg :=
    pointsEquiv_symm_mk' (L := Stacks.Ample.unitModule S) (n := 6) v hg
  rw [eB,eC] at absMap
  change (g ≫ (φ ≫ e.hom) = (g ≫ s) ≫ (c ≫ e.hom)) ↔ _
  have cancel : (g ≫ (φ ≫ e.hom) = (g ≫ s) ≫ (c ≫ e.hom)) ↔ g ≫ φ = (g ≫ s) ≫ c := by
    rw [← Category.assoc g φ, ← Category.assoc (g ≫ s) c, cancel_mono]
  rw [cancel]
  let p := AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse 6 S
  have left : (g ≫ φ) ≫ p = g ≫ toProjectiveSpaceAtUniverse b gen :=
    (Category.assoc g φ p).trans (congrArg (g ≫ ·) (toProjectiveSpaceOver_snd b gen s))
  have right : ((g ≫ s) ≫ c) ≫ p =
      (g ≫ s) ≫ toProjectiveSpaceAtUniverse (L := Stacks.Ample.unitModule S) v hg :=
    (Category.assoc (g ≫ s) c p).trans (congrArg ((g ≫ s) ≫ ·)
      (toProjectiveSpaceOver_snd (L := Stacks.Ample.unitModule S) v hg (𝟙 S)))
  constructor
  · intro eqn
    exact absMap.mp (left.symm.trans ((congrArg (· ≫ p) eqn).trans right))
  · intro h
    apply pullback.hom_ext
    · simp only [Category.assoc, φ, c, toProjectiveSpaceOver_fst, Category.comp_id] <;>
        exact congrArg (g ≫ ·) (Category.comp_id s).symm
    · exact left.trans ((absMap.mpr h).trans right.symm)

/-- Common scheme-theoretic zeros of the six specified sections on the supplied X. -/
noncomputable def sixSectionIdeal : X.IdealSheafData := ⨆ i : Fin 6, zeroScheme X H (b i.castSucc)

theorem sixSectionIdeal_le_ker {Y : Scheme.{u}} (g : Y ⟶ X) :
    sixSectionIdeal H b ≤ g.ker ↔ ∀ i : Fin 6, pullbackGlobalSections g H (b i.castSucc) = 0 := by
  rw [sixSectionIdeal, iSup_le_iff]
  exact forall_congr' fun i => ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X H (b i.castSucc) g).trans
    (factorsThrough_ideal_iff_ideal_le_ker _ g)).symm

/-- The actual fibre is isomorphic over X and over Spec k to the simultaneous zero scheme
of the first six members of the chosen subsystem. -/
theorem exists_lastFiberIso :
    ∃ e : pullback (lastPoint k) (sevenSectionsMap s H b gen) ≅ (sixSectionIdeal H b).subscheme,
      e.hom ≫ (sixSectionIdeal H b).subschemeι = pullback.snd _ _ ∧
      e.hom ≫ (sixSectionIdeal H b).subschemeι ≫ s = pullback.fst _ _ := by
  let π := sevenSectionsMap s H b gen
  let v := lastPoint k
  let A := pullback.fst v π
  let G := pullback.snd v π
  let J := sixSectionIdeal H b
  let i := J.subschemeι
  have base : G ≫ s = A := by
    rw [← sevenSectionsMap_over s H b gen, ← Category.assoc, ← pullback.condition,
      Category.assoc, lastPoint_base, Category.comp_id]
  have comm : G ≫ π = (G ≫ s) ≫ v := by rw [base]; exact pullback.condition.symm
  have le : J ≤ G.ker :=
    (sixSectionIdeal_le_ker H b G).2 ((at_lastPoint_iff s H b gen G).1 comm)
  obtain ⟨f,hf⟩ := (factorsThrough_ideal_iff_ideal_le_ker J G).2 le
  have iZero := (sixSectionIdeal_le_ker H b i).1 ((Scheme.IdealSheafData.ker_subschemeι J).symm.le)
  have ci : i ≫ π = (i ≫ s) ≫ v := (at_lastPoint_iff s H b gen i).2 iZero
  let q := pullback.lift (i ≫ s) i ci.symm
  have fac : f ≫ i = G := hf
  have qA : q ≫ A = i ≫ s := pullback.lift_fst (i ≫ s) i ci.symm
  have qG : q ≫ G = i := pullback.lift_snd (i ≫ s) i ci.symm
  have left : f ≫ q = 𝟙 _ := by
    apply pullback.hom_ext
    · calc
        (f ≫ q) ≫ A = f ≫ (i ≫ s) := (Category.assoc f q A).trans (congrArg (f ≫ ·) qA)
        _ = G ≫ s := (Category.assoc f i s).symm.trans (congrArg (· ≫ s) fac)
        _ = 𝟙 _ ≫ A := base.trans (Category.id_comp A).symm
    · calc
        (f ≫ q) ≫ G = f ≫ i := (Category.assoc f q G).trans (congrArg (f ≫ ·) qG)
        _ = 𝟙 _ ≫ G := fac.trans (Category.id_comp G).symm
  have right : q ≫ f = 𝟙 _ := by
    apply (cancel_mono i).1
    calc
      (q ≫ f) ≫ i = q ≫ G := (Category.assoc q f i).trans (congrArg (q ≫ ·) fac)
      _ = 𝟙 _ ≫ i := qG.trans (Category.id_comp i).symm
  exact ⟨⟨f,q,left,right⟩, hf, (Category.assoc f i s).symm.trans ((congrArg (· ≫ s) hf).trans base)⟩

include gen in
/-- A specified trivialization of H on the sixfold cut sends the unit section to the
restriction of the seventh chosen section. -/
theorem lastSection_trivializes_on_sixSectionIdeal :
    let D := sixSectionIdeal H b
    ∃ e : Stacks.Ample.unitModule D.subscheme ≅ (Scheme.Modules.pullback D.subschemeι).obj H,
      Scheme.Modules.Hom.app e.hom ⊤ (show Γ(Stacks.Ample.unitModule D.subscheme, ⊤) from (1 : Γ(D.subscheme, ⊤))) =
        pullbackGlobalSections D.subschemeι H (b (Fin.last 6)) := by
  intro D
  let i := D.subschemeι
  let B := GeneratingTuple.mk' H b gen
  have hz := (sixSectionIdeal_le_ker H b i).1 ((Scheme.IdealSheafData.ker_subschemeι D).symm.le)
  obtain ⟨e,he⟩ := (isomorphic_lastTuple_iff (pullbackTuple i B)).2 hz
  refine ⟨e,?_⟩
  let ev : Γ(D.subscheme,⊤) → Γ((Scheme.Modules.pullback i).obj H,⊤) :=
    fun a => Scheme.Modules.Hom.app e.hom ⊤ (show Γ(Stacks.Ample.unitModule D.subscheme,⊤) from a)
  have eqn : ev (lastCoordinates D.subscheme (Fin.last 6)) =
      pullbackGlobalSections i H (b (Fin.last 6)) := he (Fin.last 6)
  have last : lastCoordinates D.subscheme (Fin.last 6) = (1 : Γ(D.subscheme,⊤)) := if_pos rfl
  exact (congrArg ev last.symm).trans eqn

end FanoThreefolds.PanelB.Projection
end
end

section
section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelB.Pentagon
open LinearSection

variable (k : Type u) [Field k]
private noncomputable abbrev V (n : ℕ) (i : Fin (n+1)) := variableForm k n i

noncomputable def linearCuts : Fin 6 → One k 9 :=
  ![V k 9 1,V k 9 2,V k 9 5,V k 9 6,V k 9 8,
    V k 9 0+V k 9 4+V k 9 7+V k 9 9+V k 9 3]

noncomputable def finalCoordinate : One k 9 := V k 9 4+2 • V k 9 7+3 • V k 9 9+4 • V k 9 3

/-- Coordinates of the linear P³ cut out by the first six hyperplanes.
Its fourth homogeneous coordinate is the seventh projection coordinate. -/
noncomputable def centralForms : Fin 10 → One k 3 :=
  let a := V k 3 0
  let b := V k 3 1
  let c := V k 3 2
  let g := V k 3 3
  ![a,0,0,3 • a+2 • b+c+g,b,0,0,c,0,-(4 • a)-(3 • b)-(2 • c)-g]

theorem last_restricts (k : Type u) [Field k] :
    linearPart (centralForms k) (finalCoordinate k) = V k 3 3 := by
  simp only [finalCoordinate,map_add,map_nsmul,V,linearPart_variable]
  simp [centralForms]
  abel

theorem centralForms_span : Submodule.span k (Set.range (centralForms k)) = ⊤ := by
  let M := Submodule.span k (Set.range (centralForms k))
  have mem (i : Fin 10) : centralForms k i ∈ M := Submodule.subset_span (Set.mem_range_self i)
  apply top_unique
  rw [←(variableBasis k 3).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [variableBasis_apply]
  fin_cases j
  · exact mem 0
  · exact mem 4
  · exact mem 7
  · have eq : V k 3 3 = centralForms k 4+2 • centralForms k 7+
          3 • centralForms k 9+4 • centralForms k 3 := by
      simp [centralForms]
      abel
    change V k 3 3 ∈ M
    rw [eq]
    exact M.add_mem (M.add_mem (M.add_mem (mem 4) (M.nsmul_mem (mem 7) _))
      (M.nsmul_mem (mem 9) _)) (M.nsmul_mem (mem 3) _)

theorem centralForms_kill (i : Fin 6) : linearPart (centralForms k) (linearCuts k i) = 0 := by
  fin_cases i <;> simp [linearCuts,V,centralForms,map_add,linearPart_variable] <;> abel

def cutPivots : Fin 6 → Fin 10 := ![1,2,5,6,8,0]

theorem linearCuts_independent : LinearIndependent k (linearCuts k) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have coefficient := congrArg
    (fun p : One k 9 => p.val.coeff (Finsupp.single (cutPivots i) 1)) hc
  fin_cases i <;> simpa (config := { decide := true })
    [Fin.sum_univ_succ,linearCuts,cutPivots,V,variableForm,MvPolynomial.coeff_X,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)] using coefficient

theorem linearCuts_spanKernel :
    Submodule.span k (Set.range (linearCuts k)) = LinearMap.ker (linearPart (centralForms k)) := by
  have incl : Submodule.span k (Set.range (linearCuts k)) ≤ LinearMap.ker (linearPart (centralForms k)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (centralForms_kill k i)
  apply Submodule.eq_of_le_of_finrank_le incl
  have dim (n : ℕ) : Module.finrank k (One k n) = n+1 := by
    rw [Module.finrank_eq_card_basis (variableBasis k n),Fintype.card_fin]
  have rank := (linearPart (centralForms k)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (linearPart_surjective _ (centralForms_span k)),finrank_top,dim,dim] at rank
  rw [finrank_span_eq_card (linearCuts_independent k),Fintype.card_fin]
  omega

theorem centralEmbedding_kernel :
    (embedding (centralForms k) (centralForms_span k)).ker =
      ⨆ i, equationIdeal 9 1 (linearCuts k i) :=
  embedding_kernel _ _ _ (polynomial_kernel _ (linearPart_surjective _ (centralForms_span k))
    _ (linearCuts_spanKernel k))

end FanoThreefolds.PanelB.Pentagon
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelB.Pentagon.GlobalSlice
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

private def reindex : Fin 5 ≃ Fin 5 where
  toFun := ![0,4,3,2,1]
  invFun := ![0,4,3,2,1]
  left_inv := by decide
  right_inv := by decide

/-- Restricting the actual five homogeneous Plücker equations to the central
linear three-space gives the five quadrics defining the pentagon slice. -/
theorem restricted_pfaffian (i : Fin 5) :
    LinearSection.restrictForm (centralForms k) (pluckerQuadrics k i) =
      quadric k (reindex i) := by
  apply Subtype.ext
  fin_cases i <;>
    simp [LinearSection.restrictForm,pluckerQuadrics,threeTermQuadric,LinearSection.substitution_X,
      centralForms,LinearSection.variableForm,reindex,quadric,rows,coord,nsmul_eq_mul,neg_mul] <;> ring

theorem comap_plucker :
    (pluckerIdeal k).comap (LinearSection.embedding (centralForms k) (centralForms_span k)) =
      sliceIdeal k := by
  let f := LinearSection.embedding (centralForms k) (centralForms_span k)
  change (⨆ i : Fin 5, LinearSection.equationIdeal 9 2 (pluckerQuadrics k i)).comap f = _
  rw [(Scheme.IdealSheafData.map_gc f).l_iSup]
  calc
    _ = ⨆ i : Fin 5, equationIdeal k (reindex i) := by
      apply iSup_congr
      intro i
      rw [show f = LinearSection.embedding (centralForms k) (centralForms_span k) from rfl,
        LinearSection.equation_comap, restricted_pfaffian]
      rfl
    _ = sliceIdeal k := reindex.iSup_congr (fun _ => rfl)

abbrev sixHyperplanes : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData :=
  pluckerIdeal k ⊔ ⨆ i : Fin 6, formIdeal k 1 (linearCuts k i)

theorem embedding_kernel :
    ((sliceIdeal k).subschemeι ≫
      LinearSection.embedding (centralForms k) (centralForms_span k)).ker = sixHyperplanes k := by
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,← comap_plucker,
    Stacks.IdealSheaf.map_comap_of_isClosedImmersion,centralEmbedding_kernel]
  rfl

/-- The complete six-hyperplane slice of the Plücker scheme in the original
P⁹ is isomorphic over the original field to five ordinary points. -/
theorem sixHyperplanes_split_over [CharZero k] :
    ∃ e : (sixHyperplanes k).subscheme ≅ Spec (.of (Fin 5 → k)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Fin 5 → k))) =
        (sixHyperplanes k).subschemeι ≫ projToSpecCoeff k 9 := by
  let f := LinearSection.embedding (centralForms k) (centralForms_span k)
  let j := (sliceIdeal k).subschemeι ≫ f
  let i := (sixHyperplanes k).subschemeι
  have h : j.ker = i.ker := (embedding_kernel k).trans (Scheme.IdealSheafData.ker_subschemeι _).symm
  let m := IsClosedImmersion.lift j i h.le
  letI : IsIso m := IsClosedImmersion.isIso_lift j i h
  have tri : m ≫ j = i := IsClosedImmersion.lift_fac _ _ _
  obtain ⟨s,hs⟩ := split_over k
  refine ⟨asIso m ≪≫ s, ?_⟩
  change (m ≫ s.hom) ≫ _ = i ≫ _
  rw [Category.assoc,hs,← LinearSection.embedding_over (centralForms k) (centralForms_span k),
    ← Category.assoc (sliceIdeal k).subschemeι,← Category.assoc m,tri]

end
end FanoThreefolds.PanelB.Pentagon.GlobalSlice
end
end

section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelB.Pentagon.GlobalSlice
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible

variable (k : Type u) [Field k]
abbrev ambientLine : (AlgebraicGeometry.Proj (polyGrading k 9)).Modules := twistingSheaf (polyGrading k 9) 1
abbrev pluckerLine := (Scheme.Modules.pullback (pluckerIdeal k).subschemeι).obj (ambientLine k)

local instance ambientLineInvertible : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 9)) (ambientLine k) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) 1

instance projectedLineInvertible : Stacks.Ample.IsInvertibleModule _ (pluckerLine k) :=
  isInvertible_pullbackObj _ _

def forms : Fin 7 → LinearSection.One k 9 := Fin.lastCases (finalCoordinate k) (linearCuts k)
def sections (i : Fin 7) : Γ(pluckerLine k, ⊤) :=
  pullbackGlobalSections (pluckerIdeal k).subschemeι (ambientLine k)
    (degreeSection (polyGrading k 9) 1 (forms k i))

private theorem last_avoids [CharZero k] (x : AlgebraicGeometry.Proj (polyGrading k 9))
    (grassmann : x ∈ (pluckerIdeal k).support)
    (cuts : ∀ a : Fin 6, x ∈ (formIdeal k 1 (linearCuts k a)).support) :
    x ∉ (formIdeal k 1 (finalCoordinate k)).support := by
  let f := LinearSection.embedding (centralForms k) (centralForms_span k)
  let j := (sliceIdeal k).subschemeι ≫ f
  have onSlice : x ∈ (sixHyperplanes k).support := by
    change x ∈ (pluckerIdeal k ⊔ ⨆ a : Fin 6, formIdeal k 1 (linearCuts k a)).support
    rw [Scheme.IdealSheafData.support_sup,Scheme.IdealSheafData.support_iSup]
    exact ⟨grassmann,Closeds.mem_iInf.mpr cuts⟩
  have range : ((sixHyperplanes k).support : Set _) = Set.range j := by
    rw [← embedding_kernel k]
    change (j.ker.support : Set _) = Set.range j
    rw [j.support_ker,j.isClosedEmbedding.isClosed_range.closure_eq]
  change x ∈ ((sixHyperplanes k).support : Set _) at onSlice
  rw [range] at onSlice
  obtain ⟨v,hv⟩ := onSlice
  have hv' : (sliceIdeal k).subschemeι v ∈ Proj.basicOpen (polyGrading k 3) (X (3 : Fin 4)) := by
    change v ∈ Stacks.ProjectiveChart.subschemeChart (sliceIdeal k).subschemeι (3 : Fin 4)
    rw [lastChart_top k]
    exact Opens.mem_top _
  have openLast : x ∈ Proj.basicOpen (polyGrading k 9) (finalCoordinate k).val := by
    rw [← hv]
    change (sliceIdeal k).subschemeι v ∈ f ⁻¹ᵁ Proj.basicOpen (polyGrading k 9) (finalCoordinate k).val
    have coeff : LinearSection.substitution (centralForms k) (finalCoordinate k).val = X (3 : Fin 4) :=
      congrArg Subtype.val (last_restricts k)
    simpa only [f,LinearSection.embedding,Proj.map_preimage_basicOpen,coeff] using hv'
  let F := finalCoordinate k
  have eqn := Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
    (polyGrading k 9) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 10) k) (d := 1) Nat.one_pos 1
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
    (X := AlgebraicGeometry.Proj (polyGrading k 9)) (ambientLine k)
    (degreeSection (polyGrading k 9) 1 F) x).mp
  exact (congrArg (fun U : Set (AlgebraicGeometry.Proj (polyGrading k 9)) => x ∈ U) (eqn F)).mpr openLast

theorem sections_generate [CharZero k] : Stacks.ProjectiveFromSections.GeneratesStalks (sections k) := by
  classical
  apply Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem
  intro x
  let i := (pluckerIdeal k).subschemeι
  have hg : i x ∈ (pluckerIdeal k).support := by
    change i x ∈ ((pluckerIdeal k).support : Set _)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x,rfl⟩
  obtain ⟨a,avoid⟩ : ∃ a : Fin 7, i x ∉ (formIdeal k 1 (forms k a)).support := by
    by_cases h : ∀ a : Fin 6, i x ∈ (formIdeal k 1 (linearCuts k a)).support
    · exact ⟨Fin.last 6,by simpa only [forms,Fin.lastCases_last] using last_avoids k (i x) hg h⟩
    · push_neg at h
      obtain ⟨a,ha⟩ := h
      exact ⟨a.castSucc,by simpa [forms] using ha⟩
  refine ⟨a,?_⟩
  change x ∈ Stacks.NonvanishingOpen.nonvanishingOpen _ (pluckerLine k) (sections k a)
  let z := degreeSection (polyGrading k 9) 1 (forms k a)
  change x ∈ Stacks.NonvanishingOpen.nonvanishingOpen _ ((Scheme.Modules.pullback i).obj (ambientLine k))
    (pullbackGlobalSections i (ambientLine k) z)
  rw [Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections i (ambientLine k) z]
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme (ambientLine k) _ (i x)).mpr avoid

theorem sixSectionIdeal_eq :
    Projection.sixSectionIdeal (pluckerLine k) (sections k) =
      (⨆ a : Fin 6, formIdeal k 1 (linearCuts k a)).comap (pluckerIdeal k).subschemeι := by
  rw [(Scheme.IdealSheafData.map_gc _).l_iSup]
  unfold Projection.sixSectionIdeal
  apply iSup_congr
  intro i
  simp only [sections,forms,Fin.lastCases_castSucc]
  exact Stacks.Divisors.zeroScheme_pullback _ _ _

end
end FanoThreefolds.PanelB.Pentagon.GlobalSlice
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelB.Pentagon.GlobalSlice
noncomputable section

variable (k : Type u) [Field k] [CharZero k]
abbrev base := (pluckerIdeal k).subschemeι ≫ projToSpecCoeff k 9

/-- The fibre of the actual morphism given by the seven Plücker sections is
the full six-hyperplane slice, with its original-field structure map. -/
theorem projection_split_over :
    let π := Projection.sevenSectionsMap (base k) (pluckerLine k)
      (sections k) (sections_generate k)
    ∃ e : pullback (Projection.lastPoint k) π ≅ Spec (.of (Fin 5 → k)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Fin 5 → k))) =
        pullback.fst (Projection.lastPoint k) π := by
  intro π
  let D := pluckerIdeal k
  let W := Projection.sixSectionIdeal (pluckerLine k) (sections k)
  let i := (sixHyperplanes k).subschemeι
  let j := W.subschemeι ≫ D.subschemeι
  have ker : j.ker = (sixHyperplanes k) := by
    change (W.subschemeι ≫ D.subschemeι).ker = _
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι]
    dsimp only [W,D]
    rw [sixSectionIdeal_eq, Stacks.IdealSheaf.map_comap_of_isClosedImmersion,
      Scheme.IdealSheafData.ker_subschemeι,sup_comm] <;> rfl
  have eqn : i.ker = j.ker := (Scheme.IdealSheafData.ker_subschemeι _).trans ker.symm
  let l := IsClosedImmersion.lift i j eqn.le
  letI : IsIso l := IsClosedImmersion.isIso_lift i j eqn
  have lj : l ≫ i = j := IsClosedImmersion.lift_fac i j eqn.le
  obtain ⟨a,_,aOver⟩ := Projection.exists_lastFiberIso (base k) (pluckerLine k)
    (sections k) (sections_generate k)
  obtain ⟨c,cOver⟩ := sixHyperplanes_split_over k
  refine ⟨a ≪≫ asIso l ≪≫ c,?_⟩
  change ((a.hom ≫ l ≫ c.hom) ≫ _) = _
  simp only [Category.assoc,cOver]
  change a.hom ≫ l ≫ i ≫ _ = _
  rw [← Category.assoc l,lj]
  simpa only [j,Category.assoc,base,W,D] using aOver

end
end FanoThreefolds.PanelB.Pentagon.GlobalSlice
end
end

section
section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf isCoherent_twistingSheaf_polyGrading)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelB.Projection
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

noncomputable abbrev twist (k : Type u) [Field k] (n : ℤ) : (PlaneSix k).Modules :=
  twistingSheaf (polyGrading k 6) n

noncomputable instance twistInvertible (k : Type u) [Field k] (n : ℤ) :
    Stacks.Ample.IsInvertibleModule (PlaneSix k) (twist k n) :=
  Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
    (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) n

private theorem positiveTwistEuler (k : Type u) [Field k] (a : ℕ) :
    @eulerCharacteristic k _ _ (projToSpecCoeff k 6) inferInstance (twist k a)
        (isCoherent_twistingSheaf_polyGrading k 6 a) = ((7+a-1).choose a : ℕ) := by
  let p := projToSpecCoeff k 6
  let L := twist k (a : ℤ)
  letI : L.IsCoherent := isCoherent_twistingSheaf_polyGrading k 6 a
  have cmp (q : ℕ) : Module.finrank k (cohomologyOverField k p L q) =
      Module.finrank k (twistCohomology k 6 (a : ℤ) q) :=
    (cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 6 L q).toLinearEquiv.finrank_eq
  have vanish (q : ℕ) (hq : q ≠ 0) : Module.finrank k (twistCohomology k 6 (a : ℤ) q) = 0 := by
    have hz : Limits.IsZero (twistCohomology k 6 (a : ℤ) q) := by
      by_cases ht : q = 6
      · subst q
        exact isZero_twistCohomology_top_of_lt k 5 (by omega)
      · exact isZero_twistCohomology k 6 (a : ℤ) q (by omega)
    letI := ModuleCat.subsingleton_of_isZero hz
    exact Module.finrank_zero_of_subsingleton
  change eulerCharacteristic k p L = _
  rw [eulerCharacteristic_eq_finsum]
  simp only [cmp]
  rw [finsum_eq_single _ 0 (fun q hq => by simp [vanish q hq]), pow_zero, one_mul,
    (twistCohomologyIsoHomogeneous k 6 (a : ℤ) (by omega)).toLinearEquiv.finrank_eq,
    MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin] <;> simp

/-- The sixth power of the actual hyperplane bundle on polynomial projective six-space. -/
theorem hyperplaneSix (k : Type u) [Field k] (hd : topologicalKrullDim (PlaneSix k) = 6) :
    selfIntersectionNumber k (projToSpecCoeff k 6) (𝟙 _) 6 hd.le (twist k 1) = 1 := by
  let X := PlaneSix k
  let s := projToSpecCoeff k 6
  let H := twist k 1
  obtain ⟨p, deg, val, lead⟩ := tensorEulerPolynomialWithDegree s 6 hd H
  have bound : p.natDegree ≤ 6 := Polynomial.natDegree_le_iff_degree_le.mpr deg
  have expansion (x : ℚ) : p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 +
      p.coeff 3*x^3 + p.coeff 4*x^4 + p.coeff 5*x^5 + p.coeff 6*x^6 := by
    rw [Polynomial.eval_eq_sum_range' (n := 7) (by omega : p.natDegree < 7) x]
    simp [Finset.sum_range_succ]
  have sample (a : ℕ) : p.eval (a : ℚ) = ((7+a-1).choose a : ℕ) := by
    let N : X.Modules := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H (a : ℤ)
    have hN : N.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s N
    have hT : (twist k a).IsCoherent := isCoherent_twistingSheaf_polyGrading k 6 a
    let e : N ≅ twist k a := Stacks.PowerFamilyBridge.tensorPowerModuleIso X H a ≪≫
      Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf
        (polyGrading k 6) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 7) k) a
    have eqn := (val (a : ℤ)).trans (congrArg (fun z : ℤ => (z : ℚ))
      ((@eulerCharacteristic_eq_of_iso k _ X s _ N (twist k a) hN hT e).trans (positiveTwistEuler k a)))
    exact_mod_cast eqn
  have value (a : ℕ) := (expansion a).symm.trans (sample a)
  have e0 := value 0
  have e1 := value 1
  have e2 := value 2
  have e3 := value 3
  have e4 := value 4
  have e5 := value 5
  have e6 := value 6
  norm_num [Nat.choose] at e0 e1 e2 e3 e4 e5 e6
  have leading : 720 * p.coeff 6 = 1 := by
    linear_combination e6 - 6*e5 + 15*e4 - 20*e3 + 15*e2 - 6*e1 + e0
  have factorial : ((6 : ℕ).factorial : ℚ) = 720 := by norm_num [Nat.factorial]
  have product := congrArg (fun a : ℚ => a * p.coeff 6) factorial
  exact_mod_cast lead.trans (product.trans leading)

end FanoThreefolds.PanelB.Projection
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Morphisms (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)

universe u
namespace FanoThreefolds.PanelB.Projection
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- The rank of a split fibre, with the isomorphism and projection both over the original field. -/
theorem splitFiberRank {k : Type u} [Field k] {X Y : Scheme.{u}} (π : X ⟶ Y)
    (v : Spec (.of k) ⟶ Y) (m : ℕ)
    (e : pullback v π ≅ Spec (.of (Fin m → k)))
    (baseTriangle : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Fin m → k))) = pullback.fst v π) :
    IsFiniteLocallyFreeOfRank (pullback.fst v π) m := by
  rw [← baseTriangle]
  apply Stacks.Morphisms.isFiniteLocallyFreeOfRank_precomp e
  apply (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module k (Fin m → k) m).2
  exact (Module.isFiniteLocallyFreeOfRank_iff_finrank_eq (Fin m → k) m).2
    ⟨inferInstance, Module.finrank_fin_fun (R := k)⟩

/-- A finite flat dominant map between integral schemes has its function-field degree at
every rational fibre, including when the fibre is supplied independently. -/
theorem degreeAtFiber {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Y) [IsFinite π] [IsDominant π] [IsFiniteLocallyFree π]
    (v : Spec (.of k) ⟶ Y) (m : ℕ) (hf : IsFiniteLocallyFreeOfRank (pullback.fst v π) m) :
    degreeOver π = m := by
  letI : IsFiniteLocallyFreeOfRank π (degreeOver π) := Stacks.Morphisms.isFiniteLocallyFreeOfRank_degreeOver π
  let p := pullback.fst v π
  letI hd : IsFiniteLocallyFreeOfRank p (degreeOver π) :=
    IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback v π).flip
  letI : Algebra k Γ(pullback v π, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  exact (finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank p (degreeOver π) (h := hd)).2.symm.trans
    (finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank p m (h := hf)).2

/-- A projective sixfold with an ample polarization realized by a subsystem of seven sections
maps finitely and flatly onto P⁶. Its degree and its actual top intersection are measured by
one scheme-theoretic fibre. Completeness of the subsystem is unnecessary. -/
theorem degree_and_intersection_of_polarized_projection {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (hd : topologicalKrullDim X = 6) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (ample : Scheme.Modules.IsAmple X H) (π : X ⟶ PlaneSix k) (tri : π ≫ projToSpecCoeff k 6 = s)
    (pol : (Scheme.Modules.pullback π).obj (twist k 1) ≅ H)
    (v : Spec (.of k) ⟶ PlaneSix k) (m : ℕ) (hf : IsFiniteLocallyFreeOfRank (pullback.fst v π) m) :
    IsFinite π ∧ Flat π ∧ IsFiniteLocallyFreeOfRank π m ∧
      selfIntersectionNumber k s (𝟙 X) 6 hd.le H = (m : ℤ) := by
  let P := PlaneSix k
  let p := projToSpecCoeff k 6
  let L := twist k 1
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 6
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 6
  letI : P.IsSeparated := ⟨by rw [← Limits.terminal.comp_from p]; infer_instance⟩
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsProper (π ≫ p) := by rw [tri]; infer_instance
  letI : IsProper π := IsProper.of_comp π p
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback π).obj L) := isInvertible_pullbackObj π L
  letI : IsFinite π := isFinite_of_isAmple_tensorPowModule π H
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H).1 ample) L 1 (by decide)
    (pol ≪≫ (Stacks.Ample.tensorPowModuleOneIso X H).symm)
  have pdim : topologicalKrullDim P = 6 := Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 7) (by decide)
  have transport : selfIntersectionNumber k s (𝟙 X) 6 hd.le ((Scheme.Modules.pullback π).obj L) =
      selfIntersectionNumber k s (𝟙 X) 6 hd.le H :=
    intersectionNumber_eq_of_forall_iso k s (𝟙 X) 6 hd.le (fun _ => (Scheme.Modules.pullback π).obj L)
      (fun _ => H) (fun _ => ⟨pol⟩)
  letI : IsDominant π := by
    by_contra hn
    have hz := selfIntersectionNumber_pullback_eq_zero_of_not_isDominant k s p π tri 6 hn
      (by decide) hd.le pdim L
    have pos := selfIntersectionNumber_pos k s (𝟙 X) 6 hd H ample
    exact pos.ne' (transport.symm.trans hz)
  letI : SmoothOfRelativeDimension 6 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 6
  letI : Smooth p := SmoothOfRelativeDimension.smooth (n := 6) (f := p)
  letI : Flat π := doubleSolidFlat_of_finiteDominant s p π (isRegularLocalRing_stalk_of_smooth_over_field s)
    (isRegularLocalRing_stalk_of_smooth_over_field p)
  letI : IsFiniteLocallyFree π :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation π).2
      ⟨inferInstance, inferInstance, inferInstance⟩
  have degree := degreeAtFiber π v m hf
  have rank := Stacks.Morphisms.isFiniteLocallyFreeOfRank_degreeOver π
  rw [degree] at rank
  refine ⟨inferInstance, inferInstance, rank, transport.symm.trans ?_⟩
  rw [selfIntersectionNumber_pullback_of_isDominant k s p π tri 6 hd pdim L,
    degree, hyperplaneSix k pdim, mul_one]

end FanoThreefolds.PanelB.Projection
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

universe u
namespace FanoThreefolds.PanelB.Projection
attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible

variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (H : X.Modules)
  [Stacks.Ample.IsInvertibleModule X H] (b : Fin 7 → Γ(H, ⊤))
  (gen : Stacks.ProjectiveFromSections.GeneratesStalks b)

noncomputable def sevenSectionsPolarization :
    (Scheme.Modules.pullback (sevenSectionsMap s H b gen)).obj (twist k 1) ≅ H := by
  let f := Stacks.ProjectiveFromSections.toProjectiveSpaceOver b gen s
  let m := (polynomialComparison k 6).iso
  let π := sevenSectionsMap s H b gen
  let M := projectiveSpaceTwistingSheaf 6 (Spec (.of k))
  let e := (Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver b gen s).choose
  let cmp : (Scheme.Modules.pullback m.inv).obj M ≅ twist k 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 6)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 6 1
  have fac : π ≫ m.inv = f := by simp [π, sevenSectionsMap, m, f]
  exact (Scheme.Modules.pullback π).mapIso cmp.symm ≪≫ (Scheme.Modules.pullbackComp π m.inv).app _ ≪≫
    (Scheme.Modules.pullbackCongr fac).app _ ≪≫ e

/-- Seven sections and one specified split degree-five fibre compute the sixth power on the
original smooth projective sixfold. The chosen subsystem may be incomplete. -/
theorem sixthPower_of_sevenSections_splitFive [IsAlgClosed k] [CharZero k]
    [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 6)
    (ample : Scheme.Modules.IsAmple X H) (v : Spec (.of k) ⟶ PlaneSix k)
    (e : pullback v (sevenSectionsMap s H b gen) ≅ Spec (.of (Fin 5 → k)))
    (baseTriangle : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Fin 5 → k))) =
      pullback.fst v (sevenSectionsMap s H b gen)) :
    IsFinite (sevenSectionsMap s H b gen) ∧ Flat (sevenSectionsMap s H b gen) ∧
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank (sevenSectionsMap s H b gen) 5 ∧
      selfIntersectionNumber k s (𝟙 X) 6 dim.le H = 5 :=
  degree_and_intersection_of_polarized_projection s dim H ample _
    (sevenSectionsMap_over s H b gen) (sevenSectionsPolarization s H b gen) v 5 (splitFiberRank _ v 5 e baseTriangle)

end FanoThreefolds.PanelB.Projection
end
end

section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelB.Pentagon.GlobalSlice
noncomputable section

variable (k : Type u) [Field k] [CharZero k]
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- Degree measured by the finite flat projection. Only the intrinsic smooth
sixfold and integral projective structure of the ambient Plücker variety
enter here. The five-point fibre and its degree are already constructed. -/
theorem plucker_sixth_of_geometry [IsAlgClosed k] [IsIntegral (pluckerIdeal k).subscheme]
    [IsProjectiveVariety k (base k)] [Smooth (base k)]
    (dim : topologicalKrullDim (pluckerIdeal k).subscheme = 6) :
    selfIntersectionNumber k (base k) (𝟙 _) 6 dim.le (pluckerLine k) = 5 := by
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k 9))
      (ambientLine k) :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 9) 1
  have amp : Scheme.Modules.IsAmple (pluckerIdeal k).subscheme (pluckerLine k) :=
    Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion (pluckerIdeal k).subschemeι
      (ambientLine k)
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2
        (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one k 9))
  obtain ⟨e,tri⟩ := projection_split_over k
  exact (Projection.sixthPower_of_sevenSections_splitFive (base k) (pluckerLine k)
    (sections k) (sections_generate k) dim amp (Projection.lastPoint k) e tri).2.2.2

end
end FanoThreefolds.PanelB.Pentagon.GlobalSlice
end
end

section
section
open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)

universe u
namespace FanoThreefolds.PanelB.Pentagon.GlobalSlice
noncomputable section
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- The numerical degree of the actual Plücker-embedded Grassmannian is five.
Its smoothness and dimension come directly from the native Grassmannian,
independently of any smooth three-hyperplane section. -/
theorem plucker_sixth_over (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ d : topologicalKrullDim (pluckerIdeal k).subscheme = 6,
      selfIntersectionNumber k (base k) (𝟙 _) 6 d.le (pluckerLine k) = 5 := by
  let G := (pluckerIdeal k).subscheme
  let i := (pluckerIdeal k).subschemeι
  let q := (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom
  letI : IsIntegral G := Plucker.plucker_isIntegral k
  obtain ⟨e,triangle,_⟩ := polarizedPluckerModelStatement_proved k
  letI : Nonempty (Grassmannian.schemeOverRing 3 5 (.of k)) :=
    ⟨e.hom (Classical.choice (inferInstance : Nonempty G))⟩
  letI : SmoothOfRelativeDimension 6 q :=
    Grassmannian.smoothOfRelativeDimension_schemeOver 3 5 (Spec (.of k))
  letI : Smooth q := Grassmannian.smooth_schemeOver 3 5 (Spec (.of k))
  letI : Smooth (base k) := by
    change Smooth (i ≫ projToSpecCoeff k 9)
    rw [← triangle]
    exact inferInstanceAs (Smooth (e.hom ≫ q))
  have dim : topologicalKrullDim G = 6 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).trans
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 6 q)
  letI : IsVariety k (base k) := {}
  letI : IsProjectiveVariety k (base k) := by
    let b := (polynomialComparison k 9).iso
    have hb : b.hom ≫ projToSpecCoeff k 9 = (projectiveSpaceOver 9 (Spec (.of k)) ↘ Spec (.of k)) :=
      (polynomialComparison k 9).toBase
    apply (isProjectiveVariety_iff k (base k)).2
    exact ⟨inferInstance,⟨9,i ≫ b.inv,inferInstance,by rw [Category.assoc,← hb,b.inv_hom_id_assoc]⟩⟩
  exact ⟨dim,plucker_sixth_of_geometry k dim⟩

end
end FanoThreefolds.PanelB.Pentagon.GlobalSlice
end
end

