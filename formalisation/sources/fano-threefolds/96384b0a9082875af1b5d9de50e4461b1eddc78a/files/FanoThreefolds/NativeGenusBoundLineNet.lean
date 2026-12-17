import FanoThreefolds.NativeGenusBoundLineSquare
import FanoThreefolds.NativeGenusBoundProjectionCore
import FanoThreefolds.NativeGenusBoundAffineJets
import FanoThreefolds.LowGenusQuadricNet
import FanoThreefolds.PanelBLinearSubstitution
import StacksFrontier.AlgebraicGeometry.SectionProduct.Tensor

/-! The net through the rational image of the double-line system.
All ratios live on a nonempty open in the original scheme. No assertion
of generation of the system on the whole threefold is needed. -/

open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelB.LinearSection (variableBasis variableBasis_apply)
open Module

universe u v w
namespace FanoThreefolds.PanelE.GenusBound.Line
open Products Projection

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

section Coordinates
open MvPolynomial
open scoped Pointwise

variable {A : Type u} [CommRing A] [Algebra k A]
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

/-- The affine coordinate algebra of the normalized tuple, and the
homogeneous prime of its projective closure. -/
def RegularNet (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (x : Fin 6 → A) : Prop :=
  let P := (RingHom.ker (aeval x : MvPolynomial (Fin 6) k →ₐ[k] A)).homogeneousCore
    (polyGrading k 5)
  x 0 = 1 ∧ ringKrullDim (Algebra.adjoin k (Set.range x)) ≤ 2 ∧
    P.toIdeal.IsPrime ∧ 3 ≤ P.toIdeal.height ∧
    (∀ a ∈ P.toIdeal, a.totalDegree ≤ 1 → a = 0) ∧ ¬ LowRank 5 P.toIdeal ∧
    ∃ Q : Fin 3 → polyGrading k 5 2, LinearIndependent k Q ∧
      (∀ i, (Q i).val ∈ P.toIdeal) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 6) k)
        [(Q 0).val,(Q 1).val,(Q 2).val]

private theorem linear_value (e : polyGrading k 5 1 ≃ₗ[k] V) (r : V →ₗ[k] A)
    (l : polyGrading k 5 1) :
    aeval (fun i => r (e (variableBasis k 5 i))) l.val = r (e l) := by
  let z := fun i => r (e (variableBasis k 5 i))
  have same : (aeval z).toLinearMap.comp (polyGrading k 5 1).subtype = r.comp e.toLinearMap := by
    apply (variableBasis k 5).ext
    intro i
    change aeval z (variableBasis k 5 i).val = z i
    rw [variableBasis_apply]
    exact aeval_X _ _
  exact DFunLike.congr_fun same l

private theorem three_relations [FiniteDimensional k V] [FiniteDimensional k W]
    (F : V →ₗ[k] A) (T : W →ₗ[k] A) (dim : finrank k V = 21)
    (inc : LinearMap.range F ≤ LinearMap.range T) (cap : finrank k W ≤ 18) :
    ∃ Q : Fin 3 → V, LinearIndependent k Q ∧ ∀ i, F (Q i) = 0 := by
  have rn := (Submodule.finrank_mono inc).trans (T.finrank_range_le.trans cap)
  have sum := F.finrank_range_add_finrank_ker
  obtain ⟨v,ind⟩ := exists_linearIndependent_of_le_finrank
    (show 3 ≤ finrank k (LinearMap.ker F) by omega)
  exact ⟨(LinearMap.ker F).subtype ∘ v,ind.map' (LinearMap.ker F).subtype
    (LinearMap.ker F).ker_subtype,fun i => LinearMap.mem_ker.mp (v i).property⟩

private theorem quadric_values (x : Fin 6 → A) (U : Submodule k A)
    (mul : ∀ i j, x i * x j ∈ U) :
    homogeneousSubmodule (Fin 6) k 2 ≤ U.comap (aeval x).toLinearMap := by
  rw [← homogeneousSubmodule_one_pow,pow_two,homogeneousSubmodule_one_eq_span_X,
    Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hz
  change aeval x (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 6) k) ∈ U
  rw [map_mul,aeval_X,aeval_X]
  exact mul i j

private theorem independent_quadrics [FiniteDimensional k W]
    (b : Fin 6 → V) (r : V →ₗ[k] A) (T : W →ₗ[k] A) (μ : V →ₗ[k] V →ₗ[k] W)
    (prod : ∀ a c, T (μ a c) = r a * r c) (cap : finrank k W ≤ 18) :
    ∃ Q : Fin 3 → polyGrading k 5 2, LinearIndependent k Q ∧
      ∀ i, aeval (fun j => r (b j)) (Q i).val = 0 := by
  let x := fun j => r (b j)
  let F : polyGrading k 5 2 →ₗ[k] A := (aeval x).toLinearMap.comp (polyGrading k 5 2).subtype
  have dim : finrank k (polyGrading k 5 2) = 21 := by
    change finrank k (homogeneousSubmodule (Fin 6) k 2) = 21
    rw [finrank_homogeneousSubmodule,Fintype.card_fin]
    decide
  letI : Module.Finite k (polyGrading k 5 2) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 6) k 2)
  have incl := quadric_values x (LinearMap.range T)
    (fun i j => ⟨μ (b i) (b j),prod (b i) (b j)⟩)
  have inc : LinearMap.range F ≤ LinearMap.range T := by
    rintro a ⟨p,rfl⟩
    exact incl p.property
  exact three_relations F T dim inc cap

private theorem degree_one_zero (p : Ideal (MvPolynomial (Fin 6) k)) [p.IsPrime]
    (hom : p.IsHomogeneous (polyGrading k 5))
    (lin : ∀ a : polyGrading k 5 1, a.val ∈ p → a = 0)
    (a : MvPolynomial (Fin 6) k) (mem : a ∈ p) (small : a.totalDegree ≤ 1) : a = 0 := by
  rw [← sum_homogeneousComponent a]
  apply Finset.sum_eq_zero
  intro d hd
  have dc : d ≤ a.totalDegree := by simpa using Finset.mem_range.mp hd
  let c := homogeneousComponent d a
  have deg : c.IsHomogeneous d := homogeneousComponent_mem d a
  have hc : c ∈ p := homogeneousComponent_mem_of_mem hom mem d
  change c = 0
  rcases (show d = 0 ∨ d = 1 by omega) with zero | one
  · subst d
    by_contra nz
    have eq := totalDegree_eq_zero_iff_eq_C.mp (deg.totalDegree nz)
    have unit := (isUnit_iff_ne_zero.mpr (show c.coeff 0 ≠ 0 from
      fun h => nz (eq.trans (by simp [h])))).map (MvPolynomial.C (σ := Fin 6))
    exact p.notMem_of_isUnit ((congrArg IsUnit eq).mpr unit) hc
  · subst d
    exact congrArg Subtype.val (lin ⟨c,deg⟩ hc)

private theorem height_three (h : ℕ∞) (hh : ¬ h ≤ 2) : 3 ≤ h := by
  induction h using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have lg : ¬ n ≤ 2 := fun b => hh (by exact_mod_cast b)
    exact_mod_cast (show 3 ≤ n by omega)

variable [IsAlgClosed k] [CharZero k] [IsDomain A]

private theorem chart_upper (x : Fin 6 → A)
    (h : 4 ≤ (RingHom.ker (aeval x : MvPolynomial (Fin 6) k →ₐ[k] A)).height) :
    ringKrullDim (Algebra.adjoin k (Set.range x)) ≤ 2 := by
  let φ : MvPolynomial (Fin 6) k →ₐ[k] A := aeval x
  let J := RingHom.ker φ
  letI : J.IsPrime := RingHom.ker_isPrime φ
  let R := MvPolynomial (Fin 6) k ⧸ J
  obtain ⟨d,dd,_⟩ := exists_smooth_point k R
  have eq := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient
    k (MvPolynomial (Fin 6) k) J
  rw [polynomial_dimension,dd] at eq
  have nums : (6 : ℕ∞) = J.height + (d : ℕ∞) := WithBot.coe_injective eq
  have bound : (4 : ℕ∞) + d ≤ 6 := (add_le_add h le_rfl).trans_eq nums.symm
  have small : 4 + d ≤ 6 := by exact_mod_cast bound
  have db : (d : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr (by omega)
  have upper : ringKrullDim R ≤ 2 := dd.trans_le (WithBot.coe_le_coe.mpr db)
  rw [← aeval_range]
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange φ).toRingEquiv).symm.trans_le upper

/-- Three independent quadrics in six coordinates force an image of
dimension at most two if no relation is a sum of two products. -/
theorem regular_net_of_products [FiniteDimensional k W]
    (e : polyGrading k 5 1 ≃ₗ[k] V) (r : V →ₗ[k] A) (T : W →ₗ[k] A)
    (μ : V →ₗ[k] V →ₗ[k] W) (prim : ProductIdentity μ)
    (ir : Function.Injective r) (it : Function.Injective T)
    (prod : ∀ a c, T (μ a c) = r a * r c)
    (one : r (e (variableBasis k 5 0)) = 1) (cap : finrank k W ≤ 18) :
    RegularNet k (fun i => r (e (variableBasis k 5 i))) := by
  let b := fun i => e (variableBasis k 5 i)
  let x := fun i => r (b i)
  let φ : MvPolynomial (Fin 6) k →ₐ[k] A := aeval x
  let J := RingHom.ker φ
  let P := J.homogeneousCore (polyGrading k 5)
  letI hp : J.IsPrime := RingHom.ker_isPrime φ
  letI : P.toIdeal.IsPrime := hp.homogeneousCore
  have root : P.toIdeal ≤ J := Ideal.toIdeal_homogeneousCore_le _ _
  have lin : ∀ a : polyGrading k 5 1, a.val ∈ P.toIdeal → a = 0 := by
    intro a ha
    have z : r (e a) = 0 := (linear_value e r a).symm.trans (RingHom.mem_ker.mp (root ha))
    exact e.injective (ir (z.trans ((congrArg r (map_zero e)).trans (map_zero r)).symm))
  have low := degree_one_zero P.toIdeal P.isHomogeneous lin
  have high : ¬ LowRank 5 P.toIdeal := by
    rintro ⟨Q,nz,mem,l,pair⟩
    have w : φ Q.val = 0 := RingHom.mem_ker.mp (root mem)
    have val (i) : φ (l i).val = r (e (l i)) := linear_value e r _
    rw [pair,map_add,map_mul,map_mul,val,val,val,val,← prod,← prod] at w
    have same : μ (e (l 0)) (e (l 1)) = μ (e (l 2)) (-e (l 3)) := by
      rw [map_neg]
      apply it
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left w
    apply nz
    apply Subtype.ext
    change Q.val = 0
    apply MvPolynomial.funext
    intro y
    let L := ((aeval y : MvPolynomial (Fin 6) k →ₐ[k] k).toLinearMap.comp
      (polyGrading k 5 1).subtype).comp e.symm.toLinearMap
    have ev (i) : L (e (l i)) = eval y (l i).val := by
      change aeval y (e.symm (e (l i))).val = _
      rw [e.symm_apply_apply] <;> rfl
    have id := prim _ _ _ _ same L
    rw [map_neg,ev,ev,ev,ev,mul_neg] at id
    rw [pair,map_add,map_mul,map_mul,map_zero,id,neg_add_cancel]
  obtain ⟨F,ind,eq⟩ := independent_quadrics b r T μ prod cap
  have mem (i) : (F i).val ∈ P.toIdeal :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨2,(F i).property⟩
      (RingHom.mem_ker.mpr (eq i) : (F i).val ∈ J)
  have ht : 3 ≤ P.toIdeal.height := height_three _
    (fun h => high (cone_base k P.toIdeal P.isHomogeneous h low F ind mem))
  have strict : P.toIdeal < J := by
    apply lt_of_le_not_ge root
    intro le
    have ax : φ (MvPolynomial.X 0) = 1 := (aeval_X x 0).trans one
    have z : MvPolynomial.X 0 - 1 ∈ J := RingHom.mem_ker.mpr (by rw [map_sub,ax,map_one,sub_self])
    have eq := low _ (le z) ((totalDegree_sub _ _).trans (by simp))
    have h := congrArg (constantCoeff : MvPolynomial (Fin 6) k →+* k) eq
    simpa using h
  have more : 4 ≤ J.height := (show (3 : ℕ∞) + 1 ≤ P.toIdeal.height + 1 from
    add_le_add ht le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)
  exact ⟨one,chart_upper (k:=k) x more,inferInstance,ht,low,high,F,ind,mem,
    QuadricNet.regularTriple_of_equations F ind P.toIdeal mem low
      (fun pair => high ⟨F 0,ind.ne_zero 0,mem 0,pair⟩)⟩

end Coordinates

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Stacks.ProjectiveFromSections (resM resO resT nvOpen eq_div div_smul resM_smul)
open Stacks.Picard (schemePullbackClassHom)
open Stacks.Divisors (picardClass)
open ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelB (polarizationProduct)
open Flag Point LowGenus

attribute [local instance] recognitionDivisorInvertible
@[instance_reducible] noncomputable local instance lineNetTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

noncomputable def chartScalars (q : X ⟶ Spec (.of k)) (U : X.Opens) : k →+* Γ(X,U) :=
  (((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ (by simp)) ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

private noncomputable def ratioMap (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) {U : X.Opens} (hu : U ≤ nvOpen M s) :
    letI := (chartScalars q U).toAlgebra
    globalSectionsOverField k q M →ₗ[k] Γ(X,U) := by
  letI := (chartScalars q U).toAlgebra
  refine { toFun := fun x => Stacks.ProjectiveFromSections.div s hu (resT (L:=M) U x)
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y
    symm
    apply eq_div
    rw [add_smul,div_smul,div_smul]
    exact (map_add (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom x y).symm
  · intro a x
    symm
    apply eq_div
    let c : Γ(X,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ (by simp)).hom a
    change (resO (le_top : U ≤ ⊤) c * Stacks.ProjectiveFromSections.div s hu (resT (L:=M) U x)) •
      resT U s = resT (L:=M) U (c • (show Γ(M,⊤) from x))
    rw [mul_smul,div_smul]
    exact (resM_smul (le_top : U ≤ ⊤) c (show Γ(M,⊤) from x)).symm

private theorem generic_ratio_open [IsIntegral X] (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M,⊤)) (ne : s ≠ 0) :
    genericPoint X ∈ nvOpen M s := by
  have live := nonempty_nonvanishingLocus_of_ne_zero (X := X) M s ne
  rw [nonvanishingLocus_sectionsOfTop_eq] at live
  obtain ⟨x,hx⟩ := live
  exact (genericPoint_specializes x).mem_open (nvOpen M s).isOpen hx

private theorem ratio_injective [IsIntegral X] (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (s : Γ(M, ⊤)) {U : X.Opens} (hu : U ≤ nvOpen M s)
    (gen : genericPoint X ∈ U) : Function.Injective (ratioMap q M s hu) := by
  letI := (chartScalars q U).toAlgebra
  intro x y e
  by_contra ne
  let t : Γ(M,⊤) := x - y
  have off : ratioMap q M s hu (x - y) = 0 :=
    (map_sub (ratioMap q M s hu) x y).trans (sub_eq_zero.mpr e)
  have zero : resT U t = 0 := (div_smul s hu (resT U t)).symm.trans
    ((congrArg (fun a : Γ(X,U) => a • resT U s) off).trans (zero_smul _ _))
  let D := U ⊓ nvOpen M t
  letI : Nonempty D := ⟨⟨genericPoint X,gen,generic_ratio_open M t (sub_ne_zero.mpr ne)⟩⟩
  have hd : D ≤ U := inf_le_left
  have dead : resT D t = 0 :=
    (Stacks.ProjectiveFromSections.resM_resT hd t).symm.trans
      ((congrArg (fun z : Γ(M,U) => resM hd z) zero).trans
        (map_zero (M.presheaf.map (homOfLE hd).op).hom))
  exact one_ne_zero (show (1 : Γ(X,D)) = 0 from
    Stacks.ProjectiveFromSections.eq_of_smul_eq_smul t (show D ≤ nvOpen M t from inf_le_right)
      (by rw [one_smul,zero_smul,dead]))

/-- Every coordinate is the ratio of two of the actual basis sections. -/
def HasRegularNet (q : X ⟶ Spec (.of k)) (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] : Prop :=
  ∃ b : Basis (Fin 6) k (globalSectionsOverField k q M),
    let U := nvOpen M (b 0)
    letI := (chartScalars q U).toAlgebra
    Nonempty U ∧ ∃ x : Fin 6 → Γ(X,U),
      (∀ i, x i • resT (L:=M) U (b 0) = resT (L:=M) U (b i)) ∧ RegularNet k x

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 600000 in
theorem net_of_sections [IsIntegral X] (q : X ⟶ Spec (.of k)) [IsProper q] (M : X.Modules)
    [im : Stacks.Ample.IsInvertibleModule X M] (prim : ProductIdentity (productMap q M))
    (dim : sections q (pointLineClass M) = 6)
    (cap : sections q ((2 : ℤ) • pointLineClass M) ≤ 18) :
    HasRegularNet q M := by
  let N := Scheme.Modules.tensorObj M M
  letI iN : Stacks.Ample.IsInvertibleModule X N :=
    inferInstanceAs (Stacks.Ample.IsInvertibleModule X (Scheme.Modules.tensorObj M M))
  letI : M.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q M
  letI : N.IsCoherent := SheafOfModules.isCoherent_of_isInvertible k q N
  letI := finiteDimensional_globalSectionsOverField k q M
  letI := finiteDimensional_globalSectionsOverField k q N
  have cls : pointLineClass N = (2 : ℤ) • pointLineClass M := by
    rw [two_zsmul]
    exact Stacks.SheafOfModules.picardClass_schemeTensor X M M im im
  have six : (finrank k (globalSectionsOverField k q M) : ℤ) = 6 :=
    (sections_global q M im).symm.trans dim
  have eighteen : (finrank k (globalSectionsOverField k q N) : ℤ) ≤ 18 :=
    (sections_global q N iN).symm.trans_le ((congrArg (sections q) cls).trans_le cap)
  letI : Module.Finite k (polyGrading k 5 1) := Module.Finite.of_basis (variableBasis k 5)
  let e : polyGrading k 5 1 ≃ₗ[k] globalSectionsOverField k q M :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_eq_card_basis (variableBasis k 5),Fintype.card_fin]; omega)
  let b := (variableBasis k 5).map e
  let s : Γ(M,⊤) := b 0
  let U := nvOpen M s
  letI := (chartScalars q U).toAlgebra
  have gen : genericPoint X ∈ U := generic_ratio_open M s (b.ne_zero 0)
  letI : Nonempty U := ⟨⟨genericPoint X,gen⟩⟩
  have hu : U ≤ nvOpen M s := le_rfl
  let z : Γ(N,⊤) := polarizationProduct M s s
  have hz : U ≤ nvOpen N z := (le_inf hu hu).trans
    (Stacks.SectionProduct.nvOpen_tensorSectionsAt M M s s).ge
  let r := ratioMap q M s hu
  let T := ratioMap q N z hz
  have prod (x y) : T (productMap q M x y) = r x * r y := by
    rw [productMap_apply]
    have eq := Stacks.SectionProduct.map_tensorSectionsAt M M
      (homOfLE (le_top : U ≤ ⊤)) (show Γ(M,⊤) from x) (show Γ(M,⊤) from y)
    exact (congrArg (Stacks.ProjectiveFromSections.div (L := N) z hz) eq).trans
      (Stacks.SectionProduct.div_tensorSectionsAt M M s s hu hu (resT U x) (resT U y))
  have one : r (b 0) = 1 := (eq_div s hu (one_smul _ _)).symm
  refine ⟨b,⟨⟨genericPoint X,gen⟩⟩,fun i => r (b i),fun i => div_smul s hu (resT (L:=M) U (b i)),?_⟩
  exact regular_net_of_products e r T (productMap q M) prim (ratio_injective q M s hu gen)
    (ratio_injective q N z hz gen) prod one (by omega)

set_option maxHeartbeats 550000 in
theorem volume_twenty_net (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dy : topologicalKrullDim Y = 3) (v : AtVolume s dy 20) :
    ∃ i : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ Y, IsClosedImmersion i ∧
      i ≫ s = projToSpecCoeff k 1 ∧
      Nonempty ((Scheme.Modules.pullback i).obj (sheafDual (canonicalBundle s)) ≅
        twistingSheaf (polyGrading k 1) 1) ∧ LineProjection s dy i.ker 6 ∧
      let f := blowUpToBase i.ker
      let q := f ≫ s
      letI := PanelG.threefoldAnticanonicalInvertible s dy
      let H := schemePullbackClassHom f (pointLineClass (sheafDual (canonicalBundle s)))
      let E := picardClass (exceptionalIdeal i.ker)
      let B := H-(2 : ℤ) • E
      letI : Stacks.Ample.IsInvertibleModule _ (picardRep B) := isInvertible_picardRep _
      sections q B = 6 ∧ sections q ((2 : ℤ) • B) = 18 ∧ HasRegularNet q (picardRep B) := by
  have v₆ : AtVolume s dy (2*((6 : ℕ) : ℤ)+8) := by norm_num; exact v
  obtain ⟨i,hi,tri,⟨pol⟩,h⟩ := exists_line_projection (n:=6) s dy v₆ (by decide)
  letI := hi
  refine ⟨i,hi,tri,⟨pol⟩,h,?_⟩
  intro f q H E B
  obtain ⟨mem,prim,lo,up⟩ := LineProjection.quadratic_data (n:=6) s dy v₆ (by decide) i tri pol h
  obtain ⟨_,vx,_⟩ := h
  letI : IsIntegral (blowUp i.ker) := vx.toIsVariety.toIsIntegral
  letI : IsProper q := isProper_of_isProjectiveMorphism q vx.isProjective
  let M := picardRep B
  letI : Stacks.Ample.IsInvertibleModule (blowUp i.ker) M := isInvertible_picardRep _
  have cl : pointLineClass M = B := picardClass_picardRep _
  have dim : sections q B = 6 := mem.1
  have no : sections q (H-(3 : ℤ) • E) ≤ 0 := mem.2.2.1.trans (by norm_num)
  have low : (4 : ℤ)*6-6 ≤ sections q ((2 : ℤ) • B) := lo
  have high : sections q ((2 : ℤ) • B) ≤ 4*6-6 + sections q (H-(3 : ℤ) • E) := up
  have rank : sections q ((2 : ℤ) • B) = 18 := by omega
  exact ⟨dim,rank,net_of_sections q M prim (by rw [cl,dim]) (by rw [cl,rank])⟩

end FanoThreefolds.PanelE.GenusBound.Line
