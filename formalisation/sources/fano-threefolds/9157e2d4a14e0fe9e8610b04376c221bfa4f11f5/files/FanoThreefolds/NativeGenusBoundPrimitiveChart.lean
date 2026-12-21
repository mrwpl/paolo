import FanoThreefolds.NativeGenusBoundPolarSheaf
import FanoThreefolds.LowGenusPrimitiveEquations
import FanoThreefolds.PanelGRegularCutEquations

/-! A primitive hyperplane on an anticanonically embedded threefold
cuts a prime on every chart on which it has a zero. Its only vanishing
linear forms are its scalar multiples. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas
open FanoThreefolds.PanelG.RegularCut (cutTwist cutSection cutIdeal equationIdeal cutIdeal_eq_comap)

universe u
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine LowGenus Projection

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutTwistInvertible PanelG.RegularCut.cutBaseInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
variable {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}

private theorem hyperplane_chart
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (a : Fin (n+1)) (L : polyGrading k n 1) :
    ((equationIdeal L).comap j).ideal (affineChart j a) =
      Ideal.span {normalized j a L.val} := by
  simpa only [hyperplaneSystem,iSup_const,Set.range_const] using
    hyperplaneSystem_chart j (fun _ : Unit => L) a

variable [IsAlgClosed k] [CharZero k]

set_option maxHeartbeats 500000 in
/-- The generic point of the literal scheme cut by a nonzero hyperplane
does not lie on any independent hyperplane. -/
private theorem primitive_cut (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (comp : CompletePolarization s j)
    (L : polyGrading k n 1) (nz : L ≠ 0) :
    ∃ D : Y.IdealSheafData, D = (equationIdeal L).comap j ∧
      ∃ h : IsIntegral D.subscheme, letI := h;
        ∀ M : polyGrading k n 1, M ∉ Submodule.span k {L} →
          M.val ∉ ((D.subschemeι ≫ j) (genericPoint D.subscheme)).asHomogeneousIdeal := by
  obtain ⟨tri,⟨pol⟩,full⟩ := comp
  subst s
  let q := j ≫ projToSpecCoeff k n
  let A := sheafDual (canonicalBundle q)
  let H := cutTwist j 1
  letI aInv : Stacks.Ample.IsInvertibleModule Y A := PanelG.threefoldAnticanonicalInvertible q dim
  letI hInv : Stacks.Ample.IsInvertibleModule Y H := PanelG.RegularCut.cutTwistInvertible j 1
  obtain ⟨amp,rho,index,_⟩ := v
  have aH : Scheme.Modules.IsAmple Y H := Scheme.Modules.isAmple_of_iso pol.symm amp
  have cls : Y.picardClass H hInv = Y.picardClass A aInv :=
    (Y.picardClass_eq_iff _ _ _ _).mpr ⟨pol⟩
  have gen : Function.Bijective (zmultiplesHom Y.picardGroup (Y.picardClass H hInv)) := by
    rw [cls]
    exact indexOneAnticanonicalGenerator q dim amp rho index
  let R : polyGrading k n 1 →ₗ[k] globalSectionsOverField k q H := restrictForms j 1
  have inj : Function.Injective R := restrictLinear_injective j full.1
  let t : H.sections := cutSection j ⟨1,L⟩
  have ev : t.eval (op ⊤) = R L :=
    (Stacks.SheafOfModules.sectionsOfTop_eval_top _ _).trans
      (pullbackGlobalSections_eq_pullbackSectionTop j _ _)
  have nt : t.eval (op ⊤) ≠ 0 := ev.trans_ne ((map_ne_zero_iff R inj).mpr nz)
  let D := cutIdeal j ⟨1,L⟩
  letI intD : IsIntegral D.subscheme := primitiveAmpleMember_isIntegral q dim H aH gen t nt
  refine ⟨D,cutIdeal_eq_comap j ⟨1,L⟩,intD,?_⟩
  intro M off
  apply (nonvanishing_restrictForms_iff j 1 M (D.subschemeι (genericPoint D.subscheme))).mp
  apply fixedPrime_nonvanishing D H (R M)
  intro zero
  have mem : R M ∈ Submodule.span k {show globalSectionsOverField k q H from t.eval (op ⊤)} := by
    rw [← (anticanonicalMemberKernel q dim H pol aH t nt).2]
    exact (pullbackGlobalSections_eq_pullbackSectionTop D.subschemeι H (R M)).symm.trans zero
  have val : (show globalSectionsOverField k q H from t.eval (op ⊤)) = R L := ev
  rw [val] at mem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  exact off (Submodule.mem_span_singleton.mpr ⟨c,inj ((map_smul R c L).trans hc)⟩)

private theorem coord_off (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    (a : Fin (n+1)) (L : polyGrading k n 1)
    (p : Ideal (chart j a)) [p.IsPrime] (mem : normalized j a L.val ∈ p) :
    (⟨MvPolynomial.X a,isHomogeneous_X k a⟩ : polyGrading k n 1) ∉ Submodule.span k {L} := by
  letI := chartAlgebra j a
  rintro h
  obtain ⟨r,eq⟩ := Submodule.mem_span_singleton.mp h
  have eq' : r • L.val = MvPolynomial.X a := congrArg Subtype.val eq
  have sm : aeval (coordRatio j a) (r • L.val) ∈ p := by
    rw [map_smul,evaluate_ratios,Algebra.smul_def]
    exact p.mul_mem_left _ mem
  rw [eq',aeval_X,normalized_self] at sm
  exact (inferInstance : p.IsPrime).one_notMem sm

set_option maxHeartbeats 450000 in
theorem chart_prime (s : Y ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+1)) (L : polyGrading k n 1) (nz : L ≠ 0)
    (p : Ideal (chart j a)) [p.IsPrime] (mem : normalized j a L.val ∈ p) :
    (Ideal.span {normalized j a L.val}).IsPrime ∧
      ∀ M : polyGrading k n 1, M ∉ Submodule.span k {L} →
        normalized j a M.val ∉ Ideal.span {normalized j a L.val} := by
  obtain ⟨D,eq,h,off⟩ := primitive_cut s dim v j comp L nz
  letI : IsIntegral D.subscheme := h
  let i := D.subschemeι
  letI : Nonempty (subschemeChart (i ≫ j) a) :=
    ⟨⟨genericPoint D.subscheme,off _ (coord_off j a L p mem)⟩⟩
  letI : Nonempty (i ⁻¹ᵁ subschemeChart j a) :=
    inferInstanceAs (Nonempty (subschemeChart (i ≫ j) a))
  have ker : Ideal.span {normalized j a L.val} = RingHom.ker (i.app (subschemeChart j a)).hom := by
    rw [← hyperplane_chart,← eq]
    exact (congrArg (fun I : Y.IdealSheafData => I.ideal (affineChart j a))
      D.ker_subschemeι).symm.trans (Scheme.Hom.ker_apply i (affineChart j a))
  rw [ker]
  refine ⟨RingHom.ker_isPrime _,?_⟩
  intro M outside inside
  have z : normalized (i ≫ j) a M.val = 0 := RingHom.mem_ker.mp inside
  exact off M outside ((normalized_zero_iff (i ≫ j) a 1 M).mp z)

/-- Two independent primitive equations force a drop of at least two
in the dimension of the closure of a marked point. -/
private theorem drop_two (k A : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (dim : ringKrullDim A = 3) (q p : Ideal A) [q.IsPrime] [p.IsPrime]
    (one : ⊥ < q) (two : q < p) : ringKrullDim (A ⧸ p) ≤ 1 := by
  have ht : (1 : ℕ∞) ≤ q.height :=
    (by simpa using add_le_add_right (zero_le (⊥ : Ideal A).height) 1 :
      (1 : ℕ∞) ≤ (⊥ : Ideal A).height + 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime one)
  have hp : 2 ≤ p.height := (show (1 : ℕ∞) + 1 ≤ q.height + 1 from
    add_le_add ht le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime two)
  obtain ⟨d,dd,_⟩ := exists_smooth_point k (A ⧸ p)
  have eq := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient
    k A p
  rw [dim,dd] at eq
  have nums : (3 : ℕ∞) = p.height + (d : ℕ∞) := WithBot.coe_injective eq
  have bound : (2 : ℕ∞) + d ≤ 3 := (add_le_add hp le_rfl).trans_eq nums.symm
  have small : 2 + d ≤ 3 := by exact_mod_cast bound
  have db : (d : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr (by omega)
  exact dd.trans_le (WithBot.coe_le_coe.mpr db)

theorem common_zero_dimension (s : Y ⟶ Spec (.of k)) [vy : IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim Y = 3) {d : ℤ} (v : AtVolume s dim d)
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (comp : CompletePolarization s j) (a : Fin (n+1)) (L M : polyGrading k n 1)
    (nz : L ≠ 0) (outside : M ∉ Submodule.span k {L})
    (p : Ideal (chart j a)) [p.IsPrime] (mem : normalized j a L.val ∈ p)
    (mem' : normalized j a M.val ∈ p) : ringKrullDim (chart j a ⧸ p) ≤ 1 := by
  letI : IsIntegral Y := vy.toIsVariety.toIsIntegral
  letI : Nonempty (subschemeChart j a) := ⟨⟨_,chart_contains_generic j a s comp⟩⟩
  letI := chartAlgebra j a
  letI : Algebra.FiniteType k (chart j a) := chart_finite j a
  let q := Ideal.span {normalized j a L.val}
  obtain ⟨prime,off⟩ := chart_prime s dim v j comp a L nz p mem
  letI : q.IsPrime := prime
  have one : ⊥ < q := by
    refine lt_of_le_not_ge bot_le fun small => nz (linear_zero_of_mem_genericPrime j comp.2.2.1 L ?_)
    exact (normalized_zero_iff j a 1 L).mp (small (Ideal.mem_span_singleton_self _))
  have two : q < p :=
    lt_of_le_not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr mem))
      (fun smaller => off M outside (smaller mem'))
  exact drop_two k (chart j a) (dimension_of_projective_chart j a dim) q p one two

end
end FanoThreefolds.PanelE.GenusBound.GenericConic
