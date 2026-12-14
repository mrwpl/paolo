import FanoThreefolds.PanelEAnticanonicalSectionCurve
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.Tactic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

/-- Multiplication of two original global sections in the actual tensor-square sheaf. -/
noncomputable abbrev sectionTensorSquareProduct {X : Scheme.{u}} (H : X.Modules)
    (a b : Γ(H, ⊤)) : Γ(Scheme.Modules.tensorObj H H, ⊤) :=
  Stacks.SheafOfModules.tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op ⊤) H H a b

/-- Every nonzero original anticanonical linear factor dividing the product of two
    original linear sections, with a linear quotient, is proportional to one factor. -/
theorem primitiveAnticanonical_factorExchange {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProjectiveVariety k f] [Smooth f]
    (dim : topologicalKrullDim X = 3) (H : X.Modules) [inv : Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle f)) (ample : Scheme.Modules.IsAmple X H)
    (gen : Function.Bijective (zmultiplesHom X.picardGroup (X.picardClass H inv)))
    (a b c d : globalSectionsOverField k f H) (ha : a ≠ 0)
    (eq : sectionTensorSquareProduct H a b = sectionTensorSquareProduct H c d) :
    c ∈ Submodule.span k {a} ∨ d ∈ Submodule.span k {a} := by
  classical
  by_contra! outside
  let T : Finset (globalSectionsOverField k f H) := {c, d}
  have avoidable (w : globalSectionsOverField k f H) (hw : w ∈ T) :
      w ∉ Submodule.span k {a} := by
    change w ∈ insert c {d} at hw
    rcases Finset.mem_insert.mp hw with h | h
    · rw [h]
      exact outside.1
    · rw [Finset.mem_singleton.mp h]
      exact outside.2
  obtain ⟨x, _, onA, avoids⟩ :=
    primitiveMember_closedPoint_avoid_sections f dim H anti ample gen a ha T avoidable
  let nv := Stacks.Ample.nonvanishingLocus (Scheme.Modules.tensorObj H H)
  have same : Stacks.Ample.nonvanishingLocus H a ∩ Stacks.Ample.nonvanishingLocus H b =
      Stacks.Ample.nonvanishingLocus H c ∩ Stacks.Ample.nonvanishingLocus H d :=
    (Stacks.SectionProduct.nonvanishingLocus_tensorSectionsAt H H a b).symm.trans
      ((congrArg nv eq).trans (Stacks.SectionProduct.nonvanishingLocus_tensorSectionsAt H H c d))
  have hc : x ∈ Stacks.Ample.nonvanishingLocus H c := avoids c (by simp [T])
  have hd : x ∈ Stacks.Ample.nonvanishingLocus H d := avoids d (by simp [T])
  have both : x ∈ Stacks.Ample.nonvanishingLocus H a ∩ Stacks.Ample.nonvanishingLocus H b :=
    same.symm.subset ⟨hc, hd⟩
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H a x).mp both.1 onA

private theorem independent_avoids_other_line {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] {w : ι → V} (hw : LinearIndependent k w) {i j : ι} (hne : i ≠ j) :
    w i ∉ Submodule.span k {w j} := by
  intro h
  apply hw.notMem_span i
  apply Submodule.span_mono (s := {w j}) (t := w '' ({i}ᶜ)) _ h
  exact Set.singleton_subset_iff.mpr ⟨j, hne.symm, rfl⟩

/-- Rank-three and rank-four factored quadric equations both fail in any independent
    system of original anticanonical sections. The last two indices may coincide. -/
theorem anticanonical_independent_products_ne {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProjectiveVariety k f] [Smooth f]
    (dim : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle f)
    letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible f dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 invH
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber f = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass H cls = r • L} 1 →
    ∀ {ι : Type u} (w : ι → globalSectionsOverField k f H), LinearIndependent k w →
      ∀ i j p q : ι, i ≠ p → i ≠ q →
        sectionTensorSquareProduct H (w i) (w j) ≠ sectionTensorSquareProduct H (w p) (w q) := by
  let H := sheafDual (canonicalBundle f)
  letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible f dim
  refine fun ample rho index {ι} w hw i j p q hip hiq eq => ?_
  have fact := primitiveAnticanonical_factorExchange f dim H (Iso.refl H) ample
    (indexOneAnticanonicalGenerator f dim ample rho index) _ _ _ _ (hw.ne_zero i) eq
  exact fact.elim (independent_avoids_other_line hw hip.symm) (independent_avoids_other_line hw hiq.symm)

end FanoThreefolds.PanelE

end

section

namespace FanoThreefolds.PanelE

open QuadraticMap

/-- A nonzero quaternary quadratic form has a hyperplane section whose complement
    of two proper linear subspaces consists of points off the quadric. This includes
    the degenerate forms. All three linear tests are over the given field. -/
theorem fourVariableQuadric_hyperplane_test {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (Q : QuadraticForm k (Fin 4 → k)) (hQ : Q ≠ 0) :
    ∃ a c d : (Fin 4 → k) →ₗ[k] k, a ≠ 0 ∧
      c ∉ Submodule.span k {a} ∧ d ∉ Submodule.span k {a} ∧
      ∀ x, a x = 0 → c x ≠ 0 → d x ≠ 0 → Q x ≠ 0 := by
  classical
  letI : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  let diagonal (n : ℕ) := ∃ w : Fin n → k, Q.Equivalent (weightedSumSquares k w)
  have four : Module.finrank k (Fin 4 → k) = 4 := Module.finrank_fin_fun k
  obtain ⟨w, ⟨e⟩⟩ : ∃ w : Fin 4 → k, Q.Equivalent (weightedSumSquares k w) := by
    exact (congrArg diagonal four).mp Q.equivalent_weightedSumSquares
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! zero
    apply hQ
    ext x
    rw [← e.map_app x, weightedSumSquares_apply]
    simp [zero]
  let perm := Equiv.swap (0 : Fin 4) j
  let z (i : Fin 4) : (Fin 4 → k) →ₗ[k] k := (LinearMap.proj (perm i)).comp e.toLinearEquiv.toLinearMap
  let bv (i : Fin 4) := e.toLinearEquiv.symm (Pi.single (perm i) (1 : k))
  have coord (i m : Fin 4) : z i (bv m) = if i = m then 1 else 0 := by
    change (e.toLinearEquiv (e.toLinearEquiv.symm _)) (perm i) = _
    rw [e.toLinearEquiv.apply_symm_apply]
    by_cases hi : i = m
    · subst m
      simp
    · have ne : perm m ≠ perm i := fun h => hi (perm.injective h.symm)
      simp [Pi.single_apply, hi, ne, ne.symm]
  obtain ⟨r₀,h₀⟩ := IsAlgClosed.isSquare (w (perm 0))
  obtain ⟨r₁,h₁⟩ := IsAlgClosed.isSquare (-w (perm 1))
  obtain ⟨r₂,h₂⟩ := IsAlgClosed.isSquare (w (perm 2))
  obtain ⟨r₃,h₃⟩ := IsAlgClosed.isSquare (-w (perm 3))
  have rn : r₀ ≠ 0 := by
    intro zero
    exact hj (by simpa [perm, zero] using h₀)
  let c := r₀ • z 0 + r₁ • z 1
  let d := r₀ • z 0 - r₁ • z 1
  let b := r₂ • z 2 + r₃ • z 3
  let b' := r₂ • z 2 - r₃ • z 3
  let a := if b = 0 then z 2 else b
  have an : a ≠ 0 := by
    dsimp only [a]
    split_ifs with hb
    · intro hz
      have h := LinearMap.congr_fun hz (bv 2)
      simpa [coord] using h
    · exact hb
  have av : a (bv 0) = 0 := by
    by_cases hb : b = 0 <;> simp [a, hb, b, coord]
  have proper (l : (Fin 4 → k) →ₗ[k] k) (hl : l (bv 0) = r₀) :
      l ∉ Submodule.span k {a} := by
    intro inside
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp inside
    have v := LinearMap.congr_fun hr (bv 0)
    change r * a (bv 0) = l (bv 0) at v
    rw [av, mul_zero, hl] at v
    exact rn v.symm
  refine ⟨a, c, d, an, proper c (by simp [c, coord]), proper d (by simp [d, coord]), ?_⟩
  intro x ax cx dx
  have bx : b x = 0 := by
    by_cases h : b = 0
    · rw [h]; rfl
    · simpa [a, h] using ax
  have diag : Q x = ∑ i : Fin 4, w (perm i) * (z i x * z i x) := by
    rw [← e.map_app x, weightedSumSquares_apply]
    exact (Equiv.sum_comp perm (fun i => w i * (e x i * e x i))).symm
  have eq : Q x = c x * d x + b x * b' x := by
    rw [diag, Fin.sum_univ_four]
    change _ = (r₀ * z 0 x + r₁ * z 1 x) * (r₀ * z 0 x - r₁ * z 1 x) +
      (r₂ * z 2 x + r₃ * z 3 x) * (r₂ * z 2 x - r₃ * z 3 x)
    linear_combination (z 0 x)^2 * h₀ - (z 1 x)^2 * h₁ +
      (z 2 x)^2 * h₂ - (z 3 x)^2 * h₃
  rw [eq, bx, zero_mul, add_zero]
  exact mul_ne_zero cx dx

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

private def linearFormCoordinates {k : Type u} [Field k] :
    ((Fin 4 → k) →ₗ[k] k) →ₗ[k] (Fin 4 → k) where
  toFun l i := l (Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem linearForm_evaluate {k : Type u} [Field k] (l : (Fin 4 → k) →ₗ[k] k)
    (y : Fin 4 → k) : ∑ i, linearFormCoordinates l i * y i = l y := by
  classical
  have expand : ∑ i, y i • (Pi.single i 1 : Fin 4 → k) = y := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  calc
    _ = l (∑ i, y i • (Pi.single i 1 : Fin 4 → k)) := by
      simp [linearFormCoordinates, map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = l y := congrArg l expand

private theorem linearFormCoordinates_injective {k : Type u} [Field k] :
    Function.Injective (linearFormCoordinates (k := k)) := by
  intro l m eq
  apply LinearMap.ext
  intro y
  rw [← linearForm_evaluate l y, ← linearForm_evaluate m y, eq]

/-- A trivialization of the actual one-dimensional section space on an original-field
    point computes its fibre evaluations, up to the ordinary choice of field scalar. -/
private theorem evaluationCoordinates_at_kPoint {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (p : Spec (.of k) ⟶ X) (tri : p ≫ f = 𝟙 _) :
    ∃ e : globalSectionsOverField k (p ≫ f) ((Scheme.Modules.pullback p).obj H) ≃ₗ[k] k,
      ∀ v : globalSectionsOverField k f H, e (recognitionRestriction f H p v) ≠ 0 ↔
        p (IsLocalRing.closedPoint k) ∈ nonvanishingOpen X H v := by
  classical
  let L := (Scheme.Modules.pullback p).obj H
  letI : Stacks.Ample.IsInvertibleModule (Spec (.of k)) L := isInvertible_pullbackObj p H
  letI : Stacks.SheafOfModules.IsInvertible _ _ L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2
      (inferInstance : Stacks.Ample.IsInvertibleModule (Spec (.of k)) L)
  obtain ⟨unitIso⟩ := Stacks.SheafOfModules.nonempty_iso_unit_of_discreteTopology (Spec (.of k)) L
  letI : IsProper (p ≫ f) := by rw [tri]; infer_instance
  have one : Module.finrank k (globalSectionsOverField k (p ≫ f) L) = 1 :=
    (finrank_globalSectionsOverField k (p ≫ f) L).trans
      ((finrank_cohomologyOverField_eq_of_iso k (p ≫ f) unitIso 0).trans
        (recognitionConstantRank (p ≫ f)))
  obtain ⟨e₀⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one one
  let e := e₀.symm
  let z : Spec (.of k) := IsLocalRing.closedPoint k
  let r := recognitionRestriction f H p
  refine ⟨e, fun v => ?_⟩
  have triangle : z ∈ Stacks.Ample.nonvanishingLocus L (r v) ↔
      p z ∈ nonvanishingOpen X H v :=
    Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff p H v z
  constructor
  · intro h
    have hn : r v ≠ 0 := fun hz => h ((congrArg e hz).trans e.map_zero)
    have loci := nonvanishingLocus_sectionsOfTop_eq (X := Spec (.of k)) L (r v)
    have somewhere : (Stacks.Ample.nonvanishingLocus L (r v)).Nonempty :=
      (congrArg (fun U : Set (Spec (.of k)) => U.Nonempty) loci).mp
        (nonempty_nonvanishingLocus_of_ne_zero (X := Spec (.of k)) L (r v) hn)
    obtain ⟨w, hw⟩ := somewhere
    exact triangle.mp ((Subsingleton.elim w z) ▸ hw)
  · intro h hz
    have hr : r v = 0 := e.injective (hz.trans e.map_zero.symm)
    have zero : (show Γ(L, ⊤) from r v) = 0 := hr
    have empty : Stacks.Ample.nonvanishingLocus L (r v) = ∅ :=
      (congrArg (Stacks.Ample.nonvanishingLocus L) zero).trans
        (Stacks.Ample.nonvanishingLocus_zero L)
    exact empty.subset (triangle.mpr h)

/-- Every nonzero quaternary quadratic form is nonvanishing at some actual
    original-field evaluation of four independent anticanonical sections. -/
theorem anticanonicalFourSections_avoid_quadric {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProjectiveVariety k f] [Smooth f]
    (dim : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle f)
    letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible f dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 invH
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber f = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass H cls = r • L} 1 →
    ∀ w : Fin 4 → globalSectionsOverField k f H, LinearIndependent k w →
    ∀ Q : QuadraticForm k (Fin 4 → k), Q ≠ 0 → ∃ p : Spec (.of k) ⟶ X, p ≫ f = 𝟙 _ ∧
      ∃ e : globalSectionsOverField k (p ≫ f) ((Scheme.Modules.pullback p).obj H) ≃ₗ[k] k,
        Q (fun i => e (recognitionRestriction f H p (w i))) ≠ 0 := by
  classical
  let H := sheafDual (canonicalBundle f)
  letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible f dim
  refine fun ample rho index w hw Q hQ => ?_
  obtain ⟨a,c,d,an,cn,dn,test⟩ := fourVariableQuadric_hyperplane_test Q hQ
  let sectionMap := (Fintype.linearCombination k w).comp linearFormCoordinates
  have inj : Function.Injective sectionMap :=
    hw.fintypeLinearCombination_injective.comp linearFormCoordinates_injective
  have nonzero : sectionMap a ≠ 0 := fun h => an (inj (h.trans sectionMap.map_zero.symm))
  have avoidable (b : (Fin 4 → k) →ₗ[k] k) (outside : b ∉ Submodule.span k {a}) :
      sectionMap b ∉ Submodule.span k {sectionMap a} := by
    intro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    exact outside (Submodule.mem_span_singleton.mpr ⟨r, inj ((sectionMap.map_smul r a).trans hr)⟩)
  let T : Finset (globalSectionsOverField k f H) := {sectionMap c, sectionMap d}
  have avoidance (v : globalSectionsOverField k f H) (hv : v ∈ T) :
      v ∉ Submodule.span k {sectionMap a} := by
    change v ∈ insert (sectionMap c) {sectionMap d} at hv
    rcases Finset.mem_insert.mp hv with h | h
    · rw [h]; exact avoidable c cn
    · rw [Finset.mem_singleton.mp h]; exact avoidable d dn
  obtain ⟨x,hx,onA,away⟩ := primitiveMember_closedPoint_avoid_sections f dim H (Iso.refl H) ample
    (indexOneAnticanonicalGenerator f dim ample rho index) (sectionMap a) nonzero T avoidance
  let p := pointOfClosedPoint f x hx
  have tri := pointOfClosedPoint_comp f x hx
  obtain ⟨e,ev⟩ := evaluationCoordinates_at_kPoint f H p tri
  let t := e.toLinearMap.comp (recognitionRestriction f H p)
  let y := fun i => t (w i)
  have form (l : (Fin 4 → k) →ₗ[k] k) : t (sectionMap l) = l y := by
    change t (∑ i, linearFormCoordinates l i • w i) = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact linearForm_evaluate l y
  have evaluates (v : globalSectionsOverField k f H) : t v ≠ 0 ↔ x ∈ nonvanishingOpen X H v := by
    have hp : p (IsLocalRing.closedPoint k) = x := pointOfClosedPoint_apply f x hx _
    exact (congrArg (fun z : X => t v ≠ 0 ↔ z ∈ nonvanishingOpen X H v) hp).mp (ev v)
  have ax : a y = 0 := by
    rw [← form a]
    by_contra nh
    exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H _ x).mp ((evaluates _).mp nh) onA
  have away' (l : (Fin 4 → k) →ₗ[k] k) (m : sectionMap l ∈ T) : l y ≠ 0 :=
    (form l) ▸ (evaluates _).mpr (away _ m)
  exact ⟨p, tri, e, test y ax (away' c (by simp [T])) (away' d (by simp [T]))⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory
open scoped Pointwise
universe u

namespace FanoThreefolds.PanelE

/-- The evaluations of an actual homogeneous degree-two polynomial are a quadratic
    form, including all reducible and singular equations. -/
theorem quadraticForm_of_homogeneous_equation {k ι : Type*} [Field k]
    (F : MvPolynomial ι k) (hom : F.IsHomogeneous 2) :
    ∃ Q : QuadraticForm k (ι → k), ∀ x, Q x = MvPolynomial.eval x F := by
  classical
  let vars : Set (MvPolynomial ι k) := Set.range MvPolynomial.X
  have inSpan : F ∈ Submodule.span k (vars * vars) := by
    have hf : F ∈ MvPolynomial.homogeneousSubmodule ι k 2 := hom
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, pow_two,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.span_mul_span] at hf
    exact hf
  refine Submodule.span_induction (p := fun G _ =>
    ∃ Q : QuadraticForm k (ι → k), ∀ x, Q x = MvPolynomial.eval x G) ?_ ?_ ?_ ?_ inSpan
  · intro G hG
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hG
    exact ⟨QuadraticMap.proj i j, fun x => by simp⟩
  · exact ⟨0, fun x => by simp⟩
  · rintro G J _ _ ⟨Q,hQ⟩ ⟨P,hP⟩
    exact ⟨Q + P, fun x => by simp [hQ x, hP x]⟩
  · rintro c G _ ⟨Q,hQ⟩
    exact ⟨c • Q, fun x => by simp [hQ x, MvPolynomial.smul_eq_C_mul, smul_eq_mul]⟩

/-- No nonzero homogeneous degree-two equation in four independent original
    anticanonical sections vanishes on every original-field evaluation. -/
theorem anticanonicalFourSections_avoid_homogeneous_quadric {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProjectiveVariety k f] [Smooth f] (dim : topologicalKrullDim X = 3) :
    let H := sheafDual (canonicalBundle f)
    letI invH : Stacks.Ample.IsInvertibleModule X H := PanelG.threefoldAnticanonicalInvertible f dim
    let cls := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ H).2 invH
    Scheme.Modules.IsAmple X H → MMP.Mori.picardNumber f = 1 →
    IsGreatest {r : ℤ | 0 < r ∧ ∃ L : X.picardGroup, X.picardClass H cls = r • L} 1 →
    ∀ w : Fin 4 → globalSectionsOverField k f H, LinearIndependent k w →
    ∀ F : MvPolynomial (Fin 4) k, F.IsHomogeneous 2 → F ≠ 0 →
      ∃ p : Spec (.of k) ⟶ X, p ≫ f = 𝟙 _ ∧
        ∃ e : globalSectionsOverField k (p ≫ f) ((Scheme.Modules.pullback p).obj H) ≃ₗ[k] k,
          MvPolynomial.eval (fun i => e (recognitionRestriction f H p (w i))) F ≠ 0 := by
  refine fun ample rho index w hw F hom hn => ?_
  obtain ⟨Q,eval⟩ := quadraticForm_of_homogeneous_equation F hom
  have qn : Q ≠ 0 := by
    intro hz
    exact hn (hom.eq_zero_of_forall_eval_eq_zero fun x => by rw [← eval, hz]; rfl)
  obtain ⟨p,tri,e,h⟩ := anticanonicalFourSections_avoid_quadric f dim ample rho index w hw Q qn
  exact ⟨p,tri,e,fun z => h ((eval _).trans z)⟩

end FanoThreefolds.PanelE

end
